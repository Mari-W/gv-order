(** * P is closed under fusion (stage S4, decision no-fus, 2026-11-25)

    P reads its clauses at Σ and p (relation/Relation.v). This file
    proves the closure of P under renaming the held ends and under
    restricting dual pairs of the interface as one theorem:

      Prel_gfuse : p ∈ P[κ]^W _ n⟦Σ ⊢ T⟧ → fside D Σ T p → gfuse h D Σ p q →
                   q ∈ P[κ]^W _ n⟦sdrop D (kren h Σ) ⊢ T⟧

    [gfuse h D Σ p q]: h is a fusion of the held ends ([fuse_ok]), the
    restricted channels of q are those of p renamed by h together with
    D, and the threads of q are those of p with every occurrence of a
    held end o replaced by h o and every occurrence of another end by
    any end ([mcrel], compat/Occ.v). [pfuse h D p] is an instance
    ([gfuse_pfuse]). Renaming (D = ∅), internalizing (h = id) and the
    link substitution of P-Connect (h = csub o1 o2) are instances.

    [fside D Σ T p] asks that no restricted channel of p has an end in Σ,
    and, when D is not empty, that T holds no session type ([tfree T])
    and Σ holds no dual pair ([pfree Σ]). Both are needed. A process
    whose final value carries both ends of a channel is in P at a type
    that is not tfree, and restricting that channel breaks P-Stop. The
    fusion clause of the earlier definition of P excluded such a
    process, and the theorem now asks tfree T instead. P-Term asks tfree
    T as well. A τ message on a channel of Σ keeps the interface, so with
    a dual pair in Σ a received end could become restricted in p and stay
    free in q.

    The proof is a strong induction on the level with an induction over
    the steps of cost 0 inside, through the transfer of the clauses
    ([clauses_transfer]). A step of q is matched by a step of p, or, on a
    channel of D, by an offer of p followed by the dual offer of its
    successor. A link of q onto a restricted channel d that p performs
    with an end nobody holds is matched by the link of p with a new map
    that sends the two ends of d to the images of the ends of the
    removed channel.

    On P_Ξ ([Pm_gfuse]) the processes are configurations, thread i of q
    stands opposite thread i of p ([qfuse]), and the held ends of q are
    those of p renamed ([gren h Ξ]). At mode [Some N] the entries of
    every fused pair make a pair ([hfz], [hdpairs]). A synchronization of
    q on a fused channel is an offer of p followed by the dual offer of
    its successor; q fixes the second actor's decrement at the largest one
    ([hlmax]), and every level's choice of p is raised to it ([Pm_cup]).
    Q-Recv of q at mode [Some N] instantiates p's Q-Recv at the
    pullback of q's held ends ([hlow_gren_back]); the interface equation
    there follows from [hrecv] ([hrecv_env]).

    P-Held reads no protocol of a restricted end. The kind of the pending
    action on an interface end comes from the clauses ([ifc_kind]), and
    the fit of two actions on a fused pair from the pair's ⊑-duality
    ([skind_fit]). At mode [Some N] the held ends of q are taken up to
    other protocols of the same liveness on restricted ends ([hcrel],
    [hreq], [Pm_reproto]): when q reads a link of p with the two ends in
    the other order, the end that takes the new protocol is a different
    one ([hreq_link_hsty1]). *)

From GV Require Export compat.Repoint.
From GV Require relation.MRedex.

(** ** The kind of an interface end

    P-Held reads no protocol, so the kind of the pending action on an
    interface end is read off the clauses: the offer exists, and its
    clause names the head of the protocol ([ifc_kind]). Two actions whose
    protocols are dual up to ⊑ fit ([skind_fit]). *)

Lemma ifc_kind κ cm n Vl Pl VN X W Ξ T C M s e σ e' o en :
  MPsteps κ cm n Vl Pl VN X W Ξ T (C, M) → M !! s = Some e → tstep e (LSess σ) e' → o ∈ sends σ → ech o ∉ C →
  hview Ξ !! o = Some en → skind σ en.1.1.
Proof.
  intros (_ & H2 & H3 & H4 & H5 & H6 & _) He Hst Ho HoC Hen.
  assert (∀ S0 x fm, hifc C Ξ !! o = Some ((S0, x), fm) → en.1.1 = S0) as Hv.
  { intros S0 x fm L. apply lookup_hifc_Some in L as [_ [t L]]. rewrite lookup_hview, L in Hen. by injection Hen as <-. }
  destruct σ as [o1 w|o1 w|o1|o1 b|o1 b|os]; [| | | | |done]; simpl in Ho |- *; apply elem_of_singleton in Ho as ->;
    pose proof (p_act_session C M s e _ e' He Hst ltac:(simpl; set_solver)) as St.
  - destruct (H2 _ _ _ _ St) as (S0 & x & fm & m & U & S & _ & _ & _ & _ & _ & _ & L & U0 & _). rewrite (Hv _ _ _ L). eauto.
  - destruct (H3 _ _ _ _ St) as (S0 & x & fm & m & U & S & L & U0 & _). rewrite (Hv _ _ _ L). eauto.
  - destruct (H4 _ _ _ St) as (S0 & x & fm & Ξ' & L & U0 & _). by rewrite (Hv _ _ _ L).
  - destruct (H5 _ _ _ _ St) as (S0 & x & fm & S1 & S2 & Ξ' & L & U0 & _). rewrite (Hv _ _ _ L). eauto.
  - destruct (H6 _ _ _ _ St) as (S0 & x & fm & S1 & S2 & Ξ' & L & U0 & _). rewrite (Hv _ _ _ L). eauto.
Qed.

Lemma skind_fit σ σ' S S' : skind σ S → skind σ' S' → ssub (dual S) S' → lfit σ σ'.
Proof.
  intros H1 H2 Hd. apply ssub_hd in Hd. unfold sub_step in Hd.
  destruct σ, σ'; simpl; try done; simpl in H1, H2; exfalso.
  all: repeat match goal with H : ∃ _, _ |- _ => destruct H end.
  all: match goal with Ha : unfoldS ?Y = ?u, Hd : context [Types.hd (dual ?Y)] |- _ =>
         assert (unfoldS (dual Y) = dual u) as Hu by (by rewrite <-dual_unfoldS, Ha);
         rewrite (hd_of _ _ Hu) in Hd; clear Ha end.
  all: match goal with Hb : unfoldS ?X = _, Hd : context [Types.hd ?X] |- _ => rewrite (hd_of _ _ Hb) in Hd end.
  all: simpl in Hd; done.
Qed.

(** Experiment ghost-arrive (2026-12-20): the fit of two pending actions
    needs only duality up to annotations ([sdual], as [ifc_matches] of
    Q-Recv gives it), not the ⊑-duality of [mpair]. The heads decide. *)
Lemma skind_fit_sdual σ σ' S S' : skind σ S → skind σ' S' → sdual S S' → lfit σ σ'.
Proof.
  unfold sdual, seqv. intros H1 H2 Hd. specialize (Hd 1). cbn [aeq] in Hd. unfold eq_step in Hd.
  rewrite !hd_df, hd_dual in Hd.
  destruct σ, σ'; simpl; try done; simpl in H1, H2; exfalso.
  all: repeat match goal with H : ∃ _, _ |- _ => destruct H end.
  all: repeat match goal with Ha : unfoldS ?Y = _ |- _ => rewrite (hd_of _ _ Ha) in Hd; clear Ha end.
  all: simpl in Hd; done.
Qed.

(** Two session labels of the same kind. *)
Definition lsame (σ σ' : slabel) : Prop :=
  match σ, σ' with
  | SSend _ _, SSend _ _ | SRecv _ _, SRecv _ _ | SClose _, SClose _ | SSel _ _, SSel _ _
  | SBra _ _, SBra _ _ | SLink _, SLink _ => True
  | _, _ => False
  end.

Lemma lsame_link σ σ' : lsame σ σ' → slink σ ↔ slink σ'.
Proof. destruct σ, σ'; simpl; tauto. Qed.

Lemma lsame_fit σ1 σ2 σ1' σ2' : lsame σ1 σ1' → lsame σ2 σ2' → lfit σ1 σ2 → lfit σ1' σ2'.
Proof. destruct σ1, σ1'; simpl; try tauto; destruct σ2, σ2'; simpl; tauto. Qed.

(** ** Fusions of processes *)

Lemma fuse_ok_proc h D Σ (p p' : proc) : p.1 = p'.1 → fuse_ok h D Σ p → fuse_ok h D Σ p'.
Proof. intros E. unfold fuse_ok, pheld. by rewrite E. Qed.

Lemma sdrop_dom D (Σ : senv) o : o ∈ dom (sdrop D Σ) ↔ o ∈ dom Σ ∧ ech o ∉ D.
Proof.
  split.
  - intros [v Hv]%elem_of_dom. apply sdrop_lookup in Hv as [A B]. split; [by eapply elem_of_dom_2|done].
  - intros [[v Hv]%elem_of_dom B]. apply elem_of_dom. exists v. by apply sdrop_lookup.
Qed.

Lemma seqv_dual' s r : seqv s r → seqv (dual s) (dual r).
Proof. unfold seqv. rewrite !sty_df_dual. apply sequiv_dual. Qed.

Lemma chans_of_elem c (Σ : senv) : c ∈ chans_of Σ ↔ ∃ o, o ∈ dom Σ ∧ ech o = c.
Proof. unfold chans_of. rewrite elem_of_map. naive_solver. Qed.

(** An occurrence of an end o stands opposite h o when o or its dual
    end is held. A map of ends that commutes with duality fixes the image
    of the dual end of a held end, and so does the relation. *)
Definition hrel (h : cend → cend) (Σ : senv) (C : gset chan) : cend → cend → Prop :=
  λ o o', (o ∈ dom Σ ∨ edual o ∈ dom Σ ∨ ech o ∈ C) → o' = h o.

Definition gfuse (h : cend → cend) (D : gset chan) (Σ : senv) (p q : proc) : Prop :=
  fuse_ok h D Σ p ∧ q.1 = set_map (gch h) p.1 ∪ D ∧ mcrel (hrel h Σ p.1) p.2 q.2.

Definition fside (D : gset chan) (Σ : senv) (T : ty) (p : proc) : Prop :=
  p.1 ## chans_of Σ ∧ tfree T ∧ pfree Σ.

Lemma gfuse_pfuse h D Σ p : fuse_ok h D Σ p → gfuse h D Σ p (pfuse h D p).
Proof.
  intros Hh. split_and!; [done|done|]. apply mcrel_emapE. by intros e o _ _ _.
Qed.

Lemma gfuse_id Σ p : gfuse id ∅ Σ p p.
Proof.
  split_and!; [apply fuse_ok_id| |].
  - destruct p as [C E]. simpl. rewrite (right_id_L ∅ (∪)). symmetry. apply set_eq. intros c.
    rewrite elem_of_map. unfold gch. simpl. split; [by intros (? & -> & ?)|eauto].
  - rewrite <-(emapE_id_map p.2) at 2. apply mcrel_emapE. by intros e o _ _ _.
Qed.

Lemma pheld_q h D Σ p q o : gfuse h D Σ p q → pheld Σ p o → pheld (sdrop D (kren h Σ)) q (h o).
Proof.
  intros (Hh & Eq & _) Ho. pose proof (pheld_fuse h D Σ p o Hh Ho) as H.
  unfold pheld in *. by rewrite Eq.
Qed.

Lemma gfuse_compose h g D D' Σ p q r :
  gfuse h D Σ p q → gfuse g D' (sdrop D (kren h Σ)) q r →
  gfuse (g ∘ h) (D' ∪ set_map (gch g) D) Σ p r ∧
  sdrop D' (kren g (sdrop D (kren h Σ))) = sdrop (D' ∪ set_map (gch g) D) (kren (g ∘ h) Σ).
Proof.
  intros Hq Hr. pose proof Hq as (Hh & Eq & Mq). pose proof Hr as (Hg & Er & Mr).
  assert (fuse_ok g D' (sdrop D (kren h Σ)) (pfuse h D p)) as Hg'.
  { eapply fuse_ok_proc; [|exact Hg]. by rewrite Eq. }
  split; [split_and!|].
  - by apply fuse_ok_compose.
  - rewrite Er, Eq. pose proof (pfuse_compose h g D D' Σ p Hh Hg') as E.
    unfold pfuse in E. simpl in E. by injection E.
  - eapply mcrel_mono; [|exact (mcrel_compose _ _ _ _ _ Mq Mr)].
    intros e e' _. apply crel_mono. intros o o'' _ (o' & H1 & H2) Ho. simpl.
    rewrite (H1 Ho) in H2. apply H2.
    assert (pheld Σ p o ∨ pheld Σ p (edual o)) as [Ho'|Ho'].
    { unfold pheld. rewrite ech_edual. tauto. }
    + pose proof (pheld_q h D Σ p q o Hq Ho') as [A|A]; [tauto|tauto].
    + pose proof (pheld_q h D Σ p q _ Hq Ho') as A. rewrite (proj1 Hh) in A.
      unfold pheld in A. rewrite ech_edual in A. tauto.
  - exact (fuse_sdrop_compose h g D D' Σ p Hh Hg').
Qed.

(** ** Fusion of every successor *)

(** ** Fusion at a mode

    The interface of a fused process drops the ends of D from the renamed
    interface ([msdrop D (mren h Ψ)]). At mode [Some N] the two views of
    every fused pair make a pair ([mpair]: their tickets within N, their
    protocols dual up to ⊑), and every view has its counter at most its
    tickets ([mfz]). *)

Definition msdrop (D : gset chan) (Ψ : menv) : menv := filter (λ oe : cend * mentry, ech oe.1 ∉ D) Ψ.

Lemma mproj_msdrop D Ψ : mproj (msdrop D Ψ) = sdrop D (mproj Ψ).
Proof. unfold msdrop, sdrop. apply mproj_filter. by intros. Qed.

Lemma msdrop_lookup D Ψ o en : msdrop D Ψ !! o = Some en ↔ Ψ !! o = Some en ∧ ech o ∉ D.
Proof. unfold msdrop. by rewrite map_lookup_filter_Some. Qed.

Lemma msdrop_empty Ψ : msdrop ∅ Ψ = Ψ.
Proof. unfold msdrop. apply map_filter_id. intros o en _. simpl. set_solver. Qed.

Lemma msdrop_sub D Ψ : msdrop D Ψ ⊆ Ψ.
Proof. apply map_filter_subseteq. Qed.

(** Two entries make a pair, or both are idle. *)
(** [mpairi] is in relation/Relation.v. *)

Lemma mpairi_sym en en' : mpairi en en' → mpairi en' en.
Proof. intros [H|[A B]]; [left; by apply mpair_sym|by right]. Qed.

Lemma mpairi_live en en' : mpairi en en' → ¬ idle en.1.1 → mpair en en'.
Proof. intros [H|[A _]] Hn; [done|done]. Qed.

Lemma mpairi_shape en en' f f' : en.1 = f.1 → en'.1 = f'.1 → en.2.2 = f.2.2 → en'.2.2 = f'.2.2 →
  mpairi en en' → mpairi f f'.
Proof.
  intros A B C D [[T S]|[I J]]; [left; split; [by rewrite <-C, <-D|by rewrite <-A, <-B]|right].
  split; [by rewrite <-A|by rewrite <-B].
Qed.

Definition mdpairs (D : gset chan) (Ψ : menv) : Prop :=
  ∀ o en en', ech o ∈ D → Ψ !! o = Some en → Ψ !! edual o = Some en' → mpairi en en'.

(** At mode [Some N] the two entries of every fused pair make a pair
    ([mpair]: tickets within N, protocols dual up to ⊑) or are both idle
    ([mpairi]); an idle fused pair is released in q, and a link may give
    an idle end of it other tickets. [hdpairs] reads this on Ξ through h;
    under [kinj h Ξ] it is [mdpairs D] of the renamed entries
    ([hdpairs_mdpairs]). *)
Definition hdpairs (h : cend → cend) (D : gset chan) (Ξ : held) : Prop :=
  ∀ o o' he he', ech (h o) ∈ D → h o' = edual (h o) →
    Ξ !! o = Some he → Ξ !! o' = Some he' → mpairi he.2 he'.2.

Definition hfz (cm : option mode) (h : cend → cend) (D : gset chan) (Ξ : held) : Prop :=
  cnt cm (λ _, hdpairs h D Ξ).

Lemma kinj_mproj {Y} h (Ψ : menv) (m : gmap cend Y) : dom m = dom Ψ → kinj h (mproj Ψ) → kinj h m.
Proof. intros Hd Hk. apply (kinj_dom h (mproj Ψ) m); [by rewrite dom_mproj, Hd|done]. Qed.

Lemma kinj_mproj_iff h (Ψ : menv) : kinj h (mproj Ψ) ↔ kinj h Ψ.
Proof.
  split; [intros; by apply (kinj_mproj h Ψ Ψ)|]. intros Hk. apply (kinj_dom h Ψ); [by rewrite dom_mproj|done].
Qed.

Lemma mproj_fused h D Ψ : kinj h (mproj Ψ) → mproj (msdrop D (mren h Ψ)) = sdrop D (kren h (mproj Ψ)).
Proof.
  intros Hk. rewrite mproj_msdrop, mproj_mren; [done|]. apply (kinj_mproj h Ψ Ψ); [done|done].
Qed.

Lemma hfz_id cm Ξ : hfz cm id ∅ Ξ.
Proof. destruct cm; simpl; [|done]. intros o1 o2 he he' HD. set_solver. Qed.

Lemma hdpairs_mdpairs h D (Ξ : held) : kinj h Ξ → hdpairs h D Ξ ↔ mdpairs D (mren h (hview Ξ)).
Proof.
  intros Hk. assert (kinj h (hview Ξ)) as Hkv.
  { intros o1 o2 v1 v2 H1 H2. unfold hview in H1, H2. rewrite lookup_fmap in H1, H2.
    destruct (Ξ !! o1) eqn:E1, (Ξ !! o2) eqn:E2; try done. exact (Hk o1 o2 _ _ E1 E2). }
  split.
  - intros H k en en' Hk' E1 E2.
    destruct (gren_lookup_inv _ _ _ _ E1) as (o & -> & L1). destruct (gren_lookup_inv _ _ _ _ E2) as (o' & Eo' & L2).
    unfold hview in L1, L2. rewrite lookup_fmap in L1, L2.
    destruct (Ξ !! o) as [he|] eqn:F1; [|done]. destruct (Ξ !! o') as [he'|] eqn:F2; [|done].
    injection L1 as <-. injection L2 as <-. exact (H o o' he he' Hk' (eq_sym Eo') F1 F2).
  - intros H o o' he he' HD Eo F1 F2. apply (H (h o)); [done| |].
    + apply gren_lookup; [done|]. unfold hview. by rewrite lookup_fmap, F1.
    + rewrite <-Eo. apply gren_lookup; [done|]. unfold hview. by rewrite lookup_fmap, F2.
Qed.

(** Ξ' keeps the protocol, point and tickets of every entry of Ξ' that
    lies on a fused pair. *)
Definition hshD (h : cend → cend) (D : gset chan) (Ξ Ξ' : held) : Prop :=
  ∀ o he', Ξ' !! o = Some he' → ech (h o) ∈ D →
    ∃ he, Ξ !! o = Some he ∧ he.2.1 = he'.2.1 ∧ he.2.2.2 = he'.2.2.2.

Lemma hdpairs_shD h D (Ξ Ξ' : held) : hshD h D Ξ Ξ' → hdpairs h D Ξ → hdpairs h D Ξ'.
Proof.
  intros Hs H o o' he1' he2' HD Eo F1 F2.
  destruct (Hs o he1' F1 HD) as (he1 & L1 & S1 & T1).
  destruct (Hs o' he2' F2) as (he2 & L2 & S2 & T2); [by rewrite Eo, ech_edual|].
  exact (mpairi_shape _ _ _ _ S1 S2 T1 T2 (H o o' he1 he2 HD Eo L1 L2)).
Qed.

Lemma hdpairs_ext h h' D (Ξ : held) : (∀ o, o ∈ dom Ξ → h' o = h o) → hdpairs h D Ξ → hdpairs h' D Ξ.
Proof.
  intros He H o o' he he' HD Eo F1 F2. rewrite (He o (elem_of_dom_2 _ _ _ F1)) in HD, Eo.
  rewrite (He o' (elem_of_dom_2 _ _ _ F2)) in Eo. exact (H o o' he he' HD Eo F1 F2).
Qed.

Lemma hshD_refl h D Ξ : hshD h D Ξ Ξ.
Proof. intros o he' E _. by exists he'. Qed.

Lemma hshD_trans h D Ξ1 Ξ2 Ξ3 : hshD h D Ξ1 Ξ2 → hshD h D Ξ2 Ξ3 → hshD h D Ξ1 Ξ3.
Proof.
  intros H1 H2 o he3 E3 HD. destruct (H2 o he3 E3 HD) as (he2 & E2 & A2 & B2).
  destruct (H1 o he2 E2 HD) as (he1 & E1 & A1 & B1). exists he1. split_and!; [done|congruence|congruence].
Qed.

Lemma hshD_sub h D (Ξ Ξ' : held) : Ξ' ⊆ Ξ → hshD h D Ξ Ξ'.
Proof. intros Hs o he' E _. exists he'. split_and!; [by eapply lookup_weaken|done|done]. Qed.

Lemma hdpairs_monoD h D D' (Ξ : held) : D' ⊆ D → hdpairs h D Ξ → hdpairs h D' Ξ.
Proof. intros HD H o o' he he' Ho. apply H. by apply HD. Qed.

Lemma hshD_delete h D (Ξ Ξ' : held) k : hshD h D Ξ Ξ' → hshD h D Ξ (delete k Ξ').
Proof. intros H. eapply hshD_trans; [exact H|apply hshD_sub, delete_subseteq]. Qed.

Lemma hshD_filter h D (Ξ Ξ' : held) (P : cend * hentry → Prop) `{∀ x, Decision (P x)} :
  hshD h D Ξ Ξ' → hshD h D Ξ (filter P Ξ').
Proof. intros HS. eapply hshD_trans; [exact HS|apply hshD_sub, map_filter_subseteq]. Qed.

Lemma hshD_insert h D (Ξ Ξ' : held) k he : ech (h k) ∉ D → hshD h D Ξ Ξ' → hshD h D Ξ (<[k := he]> Ξ').
Proof.
  intros Hk Hs o he' E HD. apply lookup_insert_Some in E as [[-> _]|[_ E]]; [done|by apply Hs].
Qed.

Lemma hshD_hlow h D i X (Ξ Ξ' : held) : hlow i X Ξ Ξ' → hshD h D Ξ Ξ'.
Proof.
  intros (Hd & Hk & Hdec) o he' E _.
  assert (o ∈ dom Ξ) as [he L]%elem_of_dom by (rewrite <-Hd; by eapply elem_of_dom_2).
  exists he. split; [done|]. destruct (decide (he.1 ≠ i ∨ o ∈ X)) as [Hc|Hc].
  - rewrite (Hk o he L Hc) in E. by injection E as <-.
  - destruct he as [t en]. simpl in Hc.
    assert (t = i ∧ o ∉ X) as [-> HX] by (split; [destruct (decide (t = i)); [done|tauto]|tauto]).
    destruct (Hdec o en L HX (not_elem_of_empty o)) as [A B].
    destruct (decide (idle en.1.1)) as [Hi|Hi].
    + rewrite (A Hi) in E. by injection E as <-.
    + destruct (B Hi) as (a' & E' & _). rewrite E' in E. by injection E as <-.
Qed.

Lemma hshD_hown h D (A : gset cend) j (Ξ : held) : hshD h D Ξ (hown A j Ξ).
Proof.
  intros o he' E _. unfold hown in E. rewrite map_lookup_imap in E.
  destruct (Ξ !! o) as [he|] eqn:L; [|done]. simpl in E. injection E as <-. exists he.
  split; [done|]. by case_decide.
Qed.

Lemma hshD_hmove h D i j A (Ξ Ξ' : held) : (∀ e, e ∈ A → e ∈ dom Ξ → holds Ξ i e) → hmove i j A Ξ Ξ' → hshD h D Ξ Ξ'.
Proof.
  intros HA (Hd & Hk & Hmv) o he' E _.
  assert (o ∈ dom Ξ) as [he L]%elem_of_dom by (rewrite <-Hd; by eapply elem_of_dom_2).
  exists he. split; [done|]. destruct (decide (o ∈ A)) as [Ho|Ho].
  - destruct (HA o Ho (elem_of_dom_2 _ _ _ L)) as [en L']. rewrite L in L'. injection L' as ->.
    destruct (Hmv o en Ho L) as (a' & E' & _). rewrite E' in E. by injection E as <-.
  - rewrite (Hk o he L Ho) in E. by injection E as <-.
Qed.

Lemma mren_id_map (Ψ : menv) : mren id Ψ = Ψ.
Proof. apply gren_id. done. Qed.

(** Two submaps of one map with the same protocols and points are equal. *)
Lemma msub_eq (A B G : menv) : A ⊆ G → B ⊆ G → mproj A = mproj B → A = B.
Proof.
  intros HA HB Hp. rewrite map_subseteq_spec in HA, HB. apply map_eq. intros o.
  assert (o ∈ dom A ↔ o ∈ dom B) as Hd by (by rewrite <-!dom_mproj, Hp).
  destruct (A !! o) as [a|] eqn:Ea, (B !! o) as [b|] eqn:Eb.
  - pose proof (HA _ _ Ea) as G1. pose proof (HB _ _ Eb) as G2. congruence.
  - exfalso. apply elem_of_dom_2 in Ea. apply Hd in Ea. apply elem_of_dom in Ea as [? ?]. congruence.
  - exfalso. apply elem_of_dom_2 in Eb. apply Hd in Eb. apply elem_of_dom in Eb as [? ?]. congruence.
  - done.
Qed.

(** A fused environment is a given environment when both sit inside one
    map and agree on protocols and points. *)
Lemma fused_eq h' D' Ψa B G : kinj h' (mproj Ψa) →
  (∀ o en, Ψa !! o = Some en → ech (h' o) ∉ D' → G !! h' o = Some en) → B ⊆ G →
  sdrop D' (kren h' (mproj Ψa)) = mproj B → msdrop D' (mren h' Ψa) = B.
Proof.
  intros Hk Hsub HB Hp. apply (msub_eq _ _ G); [|done|by rewrite mproj_fused].
  apply map_subseteq_spec. intros k en Hk'. apply msdrop_lookup in Hk' as [Hk' HD].
  destruct (gren_lookup_inv _ _ _ _ Hk') as (o & -> & Ho). by apply Hsub.
Qed.

Lemma msub_eq_dom (A B G : menv) : A ⊆ G → B ⊆ G → dom A = dom B → A = B.
Proof.
  intros HA HB Hd. apply (msub_eq A B G HA HB). apply map_eq. intros o. rewrite !lookup_mproj.
  rewrite map_subseteq_spec in HA, HB.
  destruct (A !! o) as [a|] eqn:Ea, (B !! o) as [b|] eqn:Eb; simpl; try done.
  - pose proof (HA _ _ Ea) as G1. pose proof (HB _ _ Eb) as G2. rewrite G1 in G2. by injection G2 as ->.
  - exfalso. apply elem_of_dom_2 in Ea. rewrite Hd in Ea. apply elem_of_dom in Ea as [? ?]. congruence.
  - exfalso. apply elem_of_dom_2 in Eb. rewrite <-Hd in Eb. apply elem_of_dom in Eb as [? ?]. congruence.
Qed.

Lemma mren_sub h (A B : menv) : kinj h B → A ⊆ B → mren h A ⊆ mren h B.
Proof.
  intros Hk HAB. apply map_subseteq_spec. intros k en Hk'.
  destruct (gren_lookup_inv _ _ _ _ Hk') as (u & -> & Hu). apply gren_lookup; [done|].
  by eapply lookup_weaken.
Qed.


Lemma upair_cases' (y1 y2 z1 z2 : cend) : ({[y1]} ∪ {[y2]} : gset cend) = {[z1]} ∪ {[z2]} →
  (y1 = z1 ∧ y2 = z2) ∨ (y1 = z2 ∧ y2 = z1).
Proof.
  intros E. assert (y1 ∈ ({[z1]} ∪ {[z2]} : gset cend)) as A1 by (rewrite <-E; set_solver).
  assert (y2 ∈ ({[z1]} ∪ {[z2]} : gset cend)) as A2 by (rewrite <-E; set_solver).
  assert (z1 ∈ ({[y1]} ∪ {[y2]} : gset cend)) as B1 by (rewrite E; set_solver).
  assert (z2 ∈ ({[y1]} ∪ {[y2]} : gset cend)) as B2 by (rewrite E; set_solver).
  set_solver.
Qed.

(** The two ends of a link offer, at protocols compatible up to ⊑. *)
Lemma plink_both (Π : penv) a b Sa Sb : plink Π ({[a]} ∪ {[b]}) → a ≠ b → Π !! a = Some Sa → Π !! b = Some Sb →
  ssub Sa (dual Sb) ∧ ssub Sb (dual Sa).
Proof.
  intros (o1 & o2 & S1 & S2 & Eos & No & L1 & L2 & Hs) Nab La Lb.
  assert (∀ S S', ssub S (dual S') → ssub S' (dual S)) as Hsym.
  { intros S S' H. apply ssub_dual in H. by rewrite dual_involutive in H. }
  destruct (upair_cases' a b o1 o2 Eos) as [[-> ->]|[-> ->]].
  - rewrite La in L1. rewrite Lb in L2. injection L1 as <-. injection L2 as <-. split; [done|by apply Hsym].
  - rewrite La in L2. rewrite Lb in L1. injection L1 as <-. injection L2 as <-. split; [by apply Hsym|done].
Qed.

Lemma lok_pair (Ψ : menv) a b ea eb : lok (mctr Ψ) ({[a]} ∪ {[b]}) → a ≠ b → Ψ !! a = Some ea → Ψ !! b = Some eb →
  tlink ea.2.1 eb.2.2 ∧ tlink eb.2.1 ea.2.2.
Proof.
  intros Hl Nab La Lb. apply (Hl a b ea.2 eb.2); [done|done|unfold mctr; by rewrite lookup_fmap, La|unfold mctr; by rewrite lookup_fmap, Lb].
Qed.

Lemma lok_sub (A B : menv) os : B ⊆ A → lok (mctr A) os → lok (mctr B) os.
Proof.
  intros HBA Hl o1 o2 p1 p2 Eos No L1 L2. apply (Hl o1 o2 p1 p2 Eos No).
  - unfold mctr in *. rewrite lookup_fmap in L1 |- *. destruct (B !! o1) eqn:E; [|done].
    by rewrite (lookup_weaken _ _ _ _ E HBA).
  - unfold mctr in *. rewrite lookup_fmap in L2 |- *. destruct (B !! o2) eqn:E; [|done].
    by rewrite (lookup_weaken _ _ _ _ E HBA).
Qed.

Lemma plink_sub (A B : menv) os : B ⊆ A → (∀ o, o ∈ os → o ∈ dom B) → plink (mpen A) os → plink (mpen B) os.
Proof.
  intros HBA Hd (o1 & o2 & S1 & S2 & Eos & No & L1 & L2 & Hs). exists o1, o2, S1, S2. split_and!; [done|done| | |done].
  - assert (o1 ∈ dom B) as [e Ee]%elem_of_dom by (apply Hd; rewrite Eos; set_solver).
    unfold mpen in *. rewrite lookup_fmap in L1 |- *. by rewrite (lookup_weaken _ _ _ _ Ee HBA) in L1; rewrite Ee.
  - assert (o2 ∈ dom B) as [e Ee]%elem_of_dom by (apply Hd; rewrite Eos; set_solver).
    unfold mpen in *. rewrite lookup_fmap in L2 |- *. by rewrite (lookup_weaken _ _ _ _ Ee HBA) in L2; rewrite Ee.
Qed.

Lemma mpair_le en en' ep : en'.1 = en.1 → en'.2.2 = en.2.2 → mpair en ep → mpair en' ep.
Proof. intros E1 E2 [H1 H2]. split; [by rewrite E2|by rewrite E1]. Qed.


Lemma mwf_sub (A B : menv) : A ⊆ B → mwf B → mwf A.
Proof. intros HA HB o en Ho. apply (HB o). by eapply lookup_weaken. Qed.

Lemma mwf_insert (A : menv) o en : mwf A → fle en.2.1 en.2.2.1 → mwf (<[o := en]> A).
Proof. intros HA He o' en' Ho. apply lookup_insert_Some in Ho as [[-> <-]|[_ Ho]]; [done|by apply (HA o')]. Qed.

Lemma mwf_union (A B : menv) : mwf A → mwf B → mwf (A ∪ B).
Proof. intros HA HB o en Ho. apply lookup_union_Some_raw in Ho as [Ho|[_ Ho]]; [by apply (HA o)|by apply (HB o)]. Qed.

Lemma mwf_mren h (A : menv) : mwf A → mwf (mren h A).
Proof. intros HA o en Ho. destruct (gren_lookup_inv _ _ _ _ Ho) as (u & -> & Hu). by apply (HA u). Qed.

Lemma mwf_msdrop D (A : menv) : mwf A → mwf (msdrop D A).
Proof. intros HA. apply (mwf_sub _ A); [apply msdrop_sub|done]. Qed.

Lemma mdpairs_sub D D' (A B : menv) : D' ⊆ D →
  (∀ o en, ech o ∈ D' → B !! o = Some en → A !! o = Some en) → mdpairs D A → mdpairs D' B.
Proof.
  intros HD HAB HA o en en' Ho E1 E2. apply (HA o); [by apply HD|by apply HAB|].
  apply HAB; [by rewrite ech_edual|done].
Qed.

Lemma senv_eqv_trans (Θ1 Θ2 Θ3 : senv) : senv_eqv Θ1 Θ2 → senv_eqv Θ2 Θ3 → senv_eqv Θ1 Θ3.
Proof.
  intros H1 H2 o. specialize (H1 o). specialize (H2 o).
  inversion H1 as [a b [E1 S1] Ea Eb|Ea Eb]; inversion H2 as [b' c [E2 S2] Eb' Ec|Eb' Ec]; try congruence; constructor.
  rewrite <-Eb in Eb'. injection Eb' as <-. split; [congruence|by eapply seqv_trans].
Qed.

Lemma gfuse_conv h D Σ Σ' p q : senv_eqv Σ Σ' → gfuse h D Σ' p q → gfuse h D Σ p q.
Proof.
  intros HΣ (Hh & Eq & Hm). split_and!; [by eapply fuse_ok_conv|done|].
  eapply mcrel_mono; [|exact Hm]. intros e e' _. apply crel_mono. intros o o' _ H Ho. apply H.
  unfold hrel in *. by rewrite <-!(senv_eqv_dom _ _ HΣ).
Qed.

Lemma fside_conv D Σ Σ' T p : senv_eqv Σ Σ' → fside D Σ T p → fside D Σ' T p.
Proof.
  intros HΣ (H1 & H2 & H3). split_and!; [by rewrite <-(chans_of_conv _ _ HΣ)|done|].
  intros o. rewrite <-(senv_eqv_dom _ _ HΣ). apply H3.
Qed.


(** ** Counter facts of fusion *)

Lemma mdpairs_insert D (A : menv) k en en' : mdpairs D A → A !! k = Some en →
  (∀ ep, mpairi en ep → mpairi en' ep) → mdpairs D (<[k := en']> A).
Proof.
  intros HA Hk Hb o e1 e2 Ho E1 E2.
  assert (o ≠ edual o) as Ne by (destruct o; discriminate).
  destruct (decide (k = o)) as [<-|N1].
  - rewrite lookup_insert_eq in E1. injection E1 as <-. rewrite lookup_insert_ne in E2 by done.
    apply Hb. exact (HA k en e2 Ho Hk E2).
  - rewrite lookup_insert_ne in E1 by done. destruct (decide (k = edual o)) as [->|N2].
    + rewrite lookup_insert_eq in E2. injection E2 as <-. apply mpairi_sym, Hb, mpairi_sym. exact (HA o e1 en Ho E1 Hk).
    + rewrite lookup_insert_ne in E2 by done. exact (HA o e1 e2 Ho E1 E2).
Qed.

Lemma mdpairs_ren D D' h g (Ψ : menv) : mdpairs D (mren h Ψ) → kinj h Ψ →
  (∀ u v, u ∈ dom Ψ → v ∈ dom Ψ → ech (g u) ∈ D' → g v = edual (g u) → ech (h u) ∈ D ∧ h v = edual (h u)) →
  mdpairs D' (mren g Ψ).
Proof.
  intros HA Hk Hc k e1 e2 Ho E1 E2.
  destruct (gren_lookup_inv _ _ _ _ E1) as (u & -> & Hu). destruct (gren_lookup_inv _ _ _ _ E2) as (v & Ev & Hv).
  destruct (Hc u v) as [HD Ehv]; [by eapply elem_of_dom_2|by eapply elem_of_dom_2|done|done|].
  apply (HA (h u)); [done|by apply gren_lookup|]. rewrite <-Ehv. by apply gren_lookup.
Qed.

Lemma msdrop_insert_drop D (A : menv) k x : ech k ∈ D → msdrop D (<[k := x]> A) = msdrop D A.
Proof.
  intros Hk. apply map_eq. intros o. apply option_eq. intros en. rewrite !msdrop_lookup, lookup_insert_Some.
  split; [intros [[[<- <-]|[_ ?]] ?]; [done|by split]|]. intros [? ?]. split; [right; split; [|done]|done].
  intros ->. done.
Qed.

Lemma msdrop_insert_keep D (A : menv) k x : ech k ∉ D → msdrop D (<[k := x]> A) = <[k := x]> (msdrop D A).
Proof. intros Hk. unfold msdrop. by rewrite map_filter_insert_True. Qed.

(** A value received by the renamed process, pulled back to fresh
    channels, at every mode (compat/Rename.v has the counter-free one). *)
Lemma mpull_full κ cm n W T1 h (Ψ Ψw : menv) w (X : gset chan) :
  kinj h Ψ → set_map ech (dom Ψ) ⊆ X → mren h Ψ ##ₘ Ψw → Vm κ cm n W Ψw T1 w →
  ∃ h' w0 Ψ0, Vm κ cm n W Ψ0 T1 w0 ∧ Ψ ##ₘ Ψ0 ∧ emap h' w0 = w ∧
    (∀ o, ech o ∈ X → h' o = h o) ∧ kinj h' (Ψ ∪ Ψ0) ∧
    mren h' (Ψ ∪ Ψ0) = mren h Ψ ∪ Ψw ∧ (dcomm h → dcomm h') ∧
    (∀ o, o ∈ dom Ψ0 → ech o ∉ X) ∧
    (∀ o, o ∈ dom Ψ0 → edual (h' o) ∈ dom Ψw → edual o ∈ dom Ψ0) ∧
    (∀ o, o ∈ fends w0 → ech o ∉ X).
Proof.
  intros Hk HX Hd Hw.
  destruct (fresh_pull h (set_map ech (dom Ψw) ∪ fchans w) X) as (kc & h' & K1 & K2 & K3 & K4 & K5).
  assert (kinj (cmap kc) Ψw) as Hkk by (eapply kinj_cmap'; [apply union_subseteq_l|done]).
  assert (∀ o, o ∈ dom Ψw → h' (cmap kc o) = o) as Hback.
  { intros o Ho. apply K3. apply elem_of_union_l, elem_of_map. by exists o. }
  assert (∀ o, o ∈ fends w → h' (cmap kc o) = o) as Hbackw.
  { intros o Ho. apply K3. apply elem_of_union_r. unfold fchans. apply elem_of_map. by exists o. }
  assert (∀ o, o ∈ dom Ψ → h' o = h o) as Hext.
  { intros o Ho. apply K4, HX, elem_of_map. by exists o. }
  assert (Ψ ##ₘ mren (cmap kc) Ψw) as Hd0.
  { apply map_disjoint_spec. intros o v1 v2 H1 H2.
    apply elem_of_dom_2 in H2. rewrite gren_dom in H2 by done.
    apply elem_of_map in H2 as (o1 & -> & Ho1).
    apply (K1 (ech o1)); [apply elem_of_union_l, elem_of_map; by exists o1|].
    rewrite <-ech_cmap. apply HX, elem_of_map. eexists; split; [reflexivity|by eapply elem_of_dom_2]. }
  assert (kinj h' (Ψ ∪ mren (cmap kc) Ψw)) as Hk'.
  { apply kinj_union.
    - intros o1 o2 v1 v2 H1 H2 Heq.
      rewrite !Hext in Heq by (by eapply elem_of_dom_2). exact (Hk o1 o2 v1 v2 H1 H2 Heq).
    - intros o1 o2 v1 v2 H1 H2 Heq.
      destruct (gren_lookup_inv _ _ _ _ H1) as (a1 & -> & A1).
      destruct (gren_lookup_inv _ _ _ _ H2) as (a2 & -> & A2).
      rewrite !Hback in Heq by (by eapply elem_of_dom_2). by subst.
    - intros o1 o2 Ho1 Ho2. rewrite Hext by done.
      rewrite gren_dom in Ho2 by done. apply elem_of_map in Ho2 as (a & -> & Ha).
      rewrite Hback by done. intros Heq.
      apply elem_of_dom in Ha as [v Hv]. apply elem_of_dom in Ho1 as [u Hu].
      apply (proj1 (map_disjoint_spec (mren h Ψ) Ψw) Hd (h o1) u v); [by apply gren_lookup|].
      by rewrite Heq. }
  exists h', (emap (cmap kc) w), (mren (cmap kc) Ψw). split_and!.
  - by apply Vm_rename.
  - done.
  - rewrite emap_emap. rewrite <-(emap_id w) at 2. apply emap_ext_on.
    intros o Ho. by apply Hbackw.
  - done.
  - done.
  - rewrite gren_union by done. rewrite (gren_ext h' h Ψ Hext).
    rewrite gren_gren; [|done|].
    + f_equal. apply gren_id. intros o Ho. apply Hback, Ho.
    + eapply kinj_mono; [|exact Hk']. rewrite dom_union_L. set_solver.
  - done.
  - intros o Ho. rewrite gren_dom in Ho by done. apply elem_of_map in Ho as (o1 & -> & Ho1).
    rewrite ech_cmap. apply K1. apply elem_of_union_l, elem_of_map. by exists o1.
  - intros o Ho Hd'. rewrite gren_dom in Ho |- * by done. apply elem_of_map in Ho as (o1 & -> & Ho1).
    rewrite Hback in Hd' by done. apply elem_of_map. exists (edual o1). split; [by rewrite cmap_edual|done].
  - intros o Ho. rewrite fends_emap in Ho. apply elem_of_map in Ho as (o1 & -> & Ho1).
    rewrite ech_cmap. apply K1. apply elem_of_union_r. unfold fchans. by apply elem_of_map_2.
Qed.

(** ** Fusions of configurations

    A configuration q is a fusion of p when the restricted channels of q
    are those of p renamed together with D, and thread i of q is thread
    i of p with every held end renamed by h ([qfuse]). The held ends of
    q are those of p renamed ([gren h Ξ]). At mode [Some N] the two
    entries of every fused pair make a pair ([hfz]); the receiver of a
    fused pair can pay its decrement by Q-Recv's conjunct (design fix
    X7). *)

Definition qfuse (h : cend → cend) (D : gset chan) (Σ : senv) (p q : config) : Prop :=
  fuse_ok h D Σ (erase p) ∧ q.1 = set_map (gch h) p.1 ∪ D ∧ mrel (hrel h Σ p.1) p.2 q.2.

(** The held ends a fused configuration may take: at mode None any with
    an equivalent interface, at mode [Some N] exactly the fused ones. *)
Definition hcrel (cm : option mode) (C : gset chan) (Ξa Ξb : held) : Prop :=
  match cm with None => senv_eqv (mproj (hifc C Ξa)) (mproj (hifc C Ξb)) | Some _ => Ξa = Ξb end.

Lemma hcrel_refl cm C Ξ : hcrel cm C Ξ Ξ.
Proof. destruct cm; simpl; [done|apply senv_eqv_refl]. Qed.

Lemma Pm_hcrel κ cm n W Ξa Ξb T q : hcrel cm q.1 Ξa Ξb → Pm κ cm n W Ξa T q → Pm κ cm n W Ξb T q.
Proof. destruct cm; simpl; [by intros <-|apply Pm_none_conv]. Qed.

Lemma qfuse_gfuse h D Σ p q : qfuse h D Σ p q → gfuse h D Σ (erase p) (erase q).
Proof. intros (A & B & C). split_and!; [done|done|by apply mcrel_of_mrel]. Qed.

(** An end held up to duality whose image lies on a renamed restricted
    channel is an end of that channel. *)
Lemma fuse_chan h D Σ p a c : fuse_ok h D Σ p → pheld Σ p a ∨ pheld Σ p (edual a) → c ∈ p.1 →
  ech (h a) = gch h c → ech a = c.
Proof.
  intros (Hd & Hi & Hp & HDc & _) Ha Hc E. unfold gch in E.
  assert (pheld Σ p (EPos c)) as Hc' by (by right).
  assert (ech (h (EPos c)) ∉ D) as NcD.
  { intros HD. apply (HDc _ HD). change (ech (h (EPos c))) with (gch h c). by apply elem_of_map_2. }
  assert (∀ b, pheld Σ p b → ech (h b) = ech (h (EPos c)) → ech b = c) as Hb.
  { intros b Hb' Eb. apply ech_eq in Eb as [Eb|Eb].
    - by rewrite <-(Hi _ _ Hc' Hb' Eb).
    - destruct (Hp b (EPos c) Hb' Hc' Eb) as [E2|HD].
      + rewrite <-(edual_edual b), <-E2. done.
      + exfalso. apply NcD. by rewrite Eb, ech_edual. }
  destruct Ha as [H|H]; [by apply Hb|].
  rewrite <-ech_edual. apply Hb; [done|]. by rewrite (Hd a), ech_edual.
Qed.

(** Every held end of a configuration is an end of its interface or of
    a restricted channel. *)
Lemma held_pheld (p : config) Ξ o : o ∈ dom Ξ → pheld (mproj (hifc p.1 Ξ)) (erase p) o.
Proof.
  intros Ho. destruct (decide (ech o ∈ p.1)) as [H|H]; [by right|left].
  rewrite dom_mproj. by apply dom_hifc.
Qed.

Lemma fuse_kinj_held h D (p : config) Ξ : fuse_ok h D (mproj (hifc p.1 Ξ)) (erase p) → kinj h Ξ.
Proof.
  intros (_ & Hi & _) o1 o2 v1 v2 H1 H2 E.
  apply Hi; [apply held_pheld; by eapply elem_of_dom_2|apply held_pheld; by eapply elem_of_dom_2|done].
Qed.

Lemma hview_gren h (Ξ : held) : kinj h Ξ → hview (gren h Ξ) = mren h (hview Ξ).
Proof. intros Hk. unfold hview. symmetry. by apply gren_fmap. Qed.

(** The interface of a fused configuration. *)
Lemma hifc_fused h D (p : config) Ξ C' :
  fuse_ok h D (mproj (hifc p.1 Ξ)) (erase p) → C' = set_map (gch h) p.1 ∪ D →
  hifc C' (gren h Ξ) = msdrop D (mren h (hifc p.1 Ξ)).
Proof.
  intros Hok ->. pose proof (fuse_kinj_held h D p Ξ Hok) as Hk.
  pose proof Hok as (Hd & _ & _ & HDc & _).
  assert (kinj h (hview Ξ)) as Hkv by (apply (kinj_mono h Ξ); [by rewrite dom_hview|done]).
  assert (kinj h (hifc p.1 Ξ)) as Hki by (apply (kinj_mono h (hview Ξ)); [apply dom_filter_subseteq|done]).
  apply map_eq. intros k. apply option_eq. intros en.
  unfold hifc at 1. rewrite map_lookup_filter_Some, msdrop_lookup, hview_gren by done. simpl. split.
  - intros [Hl Hn]. destruct (gren_lookup_inv _ _ _ _ Hl) as (o & -> & Ho).
    split; [|set_solver]. apply gren_lookup; [done|].
    unfold hifc. apply map_lookup_filter_Some. split; [done|]. simpl. intros Hp. apply Hn.
    apply elem_of_union_l. rewrite (ech_gch h o Hd). by apply elem_of_map_2.
  - intros [Hl Hn]. destruct (gren_lookup_inv _ _ _ _ Hl) as (o & -> & Ho).
    unfold hifc in Ho. apply map_lookup_filter_Some in Ho as [Ho Hnp]. simpl in Hnp.
    split; [by apply gren_lookup|].
    intros Hin. apply elem_of_union in Hin as [Hin|Hin]; [|done].
    apply elem_of_map in Hin as (c & Ec & Hc). apply Hnp.
    rewrite (fuse_chan h D _ (erase p) o c Hok); [done| |done|done].
    left. apply held_pheld. rewrite <-dom_hview. by eapply elem_of_dom_2.
Qed.

Lemma mproj_hifc_fused h D (p : config) Ξ C' :
  fuse_ok h D (mproj (hifc p.1 Ξ)) (erase p) → C' = set_map (gch h) p.1 ∪ D →
  mproj (hifc C' (gren h Ξ)) = sdrop D (kren h (mproj (hifc p.1 Ξ))).
Proof.
  intros Hok HC. rewrite (hifc_fused h D p Ξ C' Hok HC). apply mproj_fused.
  apply (fuse_ok_kinj _ _ _ _ Hok).
Qed.

(** The obligations a fusion carries to the fused successors, at a mode. *)
Definition mfclosed (κ : ctable) (cm : option mode) (Xs Xt : mprel) : Prop :=
  ∀ W Ξ T p q h D Ξ', Xs W Ξ T p → fside D (mproj (hifc p.1 Ξ)) T (erase p) →
    qfuse h D (mproj (hifc p.1 Ξ)) p q → hfz cm h D Ξ → hcrel cm q.1 (hforget D (gren h Ξ)) Ξ' → Xt W Ξ' T q.

Definition mflow (κ : ctable) (cm : option mode) (n : Ix) : Prop :=
  ∀ j, olt j n → mfclosed κ cm (Pm κ cm j) (Pm κ cm j).

Section transfer.
  Context (κ : ctable) (cm : option mode) (n : Ix).

  Lemma at_cost_transfer Xs Xt c W Ξ T p q h D Ξ' :
    mflow κ cm n → mfclosed κ cm Xs Xt → fside D (mproj (hifc p.1 Ξ)) T (erase p) →
    qfuse h D (mproj (hifc p.1 Ξ)) p q → hfz cm h D Ξ → hcrel cm q.1 (hforget D (gren h Ξ)) Ξ' →
    mat_cost_P n c (Pm κ cm) Xs W Ξ T p → mat_cost_P n c (Pm κ cm) Xt W Ξ' T q.
  Proof.
    intros HL HX Hs Hf Hz HΞ [A B]. split.
    - intros Hc. eapply HX; [by apply A|done|done|done|done].
    - intros Hc j Hj. eapply (HL j (oadd_lt _ _ _ Hc Hj)); [by apply B|done|done|done|done].
  Qed.
End transfer.


(** ** Thread steps of related terms *)

Lemma thread_back (R : cend → cend → Prop) e e' α' f' : crel R e e' → tstep e' α' f' →
  ∃ a a', act e = Some a ∧ act e' = Some a' ∧ arel R a a' ∧ offers a' α'.
Proof.
  intros Hc Hs. destruct (act_step _ _ _ Hs) as (a' & Ha' & Ho).
  destruct (crel_act R e e' Hc) as [[_ E]|(a & a'' & Ha & Ha'' & Har)]; [congruence|].
  rewrite Ha' in Ha''. injection Ha'' as <-. eauto 10.
Qed.

(** A redex of a fused configuration stands opposite a redex of the
    configuration. *)
Lemma waits_back_gen (R : cend → cend → Prop) (p q : config) s o' :
  mrel R p.2 q.2 → waits q s o' → ∃ o, waits p s o ∧ R o o'.
Proof.
  intros Hr (e' & σ' & f' & He' & Hst & Ho').
  destruct (mrel_lookup_r R p.2 q.2 s e' Hr He') as (e & He & Hc).
  destruct (thread_back R e e' _ f' Hc Hst) as (a & a' & Ha & Ha' & Har & Hoff').
  destruct a' as [| | |v0|o0|o0 v0|o0|z1 z2|o0 k0|o0|od9]; destruct σ' as [o1 w|o1 w|o1|o1 k|o1 k|os];
    simpl in Hoff'; try done; destruct a as [| | |v1|b0|b0 v1|b0|b1 b2|b0 k1|b0|od8]; simpl in Har; try done.
  - destruct Hoff' as [<- Hv]. destruct (act_offer e _ (LSess (SRecv b0 w)) Ha (conj eq_refl Hv)) as [f Hff].
    exists b0. split; [exists e, (SRecv b0 w), f; simpl; split_and!; [done|done|set_solver]|].
    simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
  - destruct Hoff' as [<- <-]. destruct Har as [Rb _].
    destruct (act_offer e _ (LSess (SSend b0 v1)) Ha (conj eq_refl eq_refl)) as [f Hff].
    exists b0. split; [exists e, (SSend b0 v1), f; simpl; split_and!; [done|done|set_solver]|].
    simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
  - subst o1. destruct (act_offer e _ (LSess (SClose b0)) Ha eq_refl) as [f Hff].
    exists b0. split; [exists e, (SClose b0), f; simpl; split_and!; [done|done|set_solver]|].
    simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
  - destruct Har as [R1 R2]. destruct (act_offer e _ (LSess (SLink ({[b1]} ∪ {[b2]}))) Ha eq_refl) as [f Hff].
    subst os. apply elem_of_union in Ho' as [Ho'|Ho']; apply elem_of_singleton in Ho' as ->;
      [exists b1|exists b2]; (split; [|done]); exists e, (SLink ({[b1]} ∪ {[b2]})), f; simpl; split_and!; try done; set_solver.
  - destruct Hoff' as [<- <-]. destruct Har as [Rb ->].
    destruct (act_offer e _ (LSess (SSel b0 k0)) Ha (conj eq_refl eq_refl)) as [f Hff].
    exists b0. split; [exists e, (SSel b0 k0), f; simpl; split_and!; [done|done|set_solver]|].
    simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
  - subst o1. destruct (act_offer e _ (LSess (SBra b0 k)) Ha eq_refl) as [f Hff].
    exists b0. split; [exists e, (SBra b0 k), f; simpl; split_and!; [done|done|set_solver]|].
    simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
Qed.

(** At mode [Some N] a configuration in the clauses waits only on ends
    it holds or on restricted ends, so a thread of a fused configuration
    that waits on the image of a restricted end waits on that end. *)
Lemma waits_fused κ N n Vl Pl VN X W Ξ T (pc q : config) h D Σ :
  MPclauses κ (Some N) n Vl Pl VN X W Ξ T pc → qfuse h D Σ pc q → senv_eqv (mproj (hifc pc.1 Ξ)) Σ →
  ∀ s o, waits q s (h o) → ech o ∈ pc.1 → waits pc s o.
Proof.
  intros (_ & _ & Hk & HS) (Hok & _ & Hm) Heq s o Hw Hc. cbn [cnt] in Hk.
  destruct (waits_back_gen _ pc q s (h o) Hm Hw) as (o0 & Hw0 & R0).
  assert (pheld Σ (erase pc) o0) as Hp0.
  { destruct (decide (ech o0 ∈ pc.1)) as [Y|Nc]; [right; exact Y|left].
    assert (o0 ∈ dom Ξ) as Hd0.
    { pose proof Hw0 as (e & σ & e' & He & Hst & Ho). destruct σ as [o1 w|o1 w|o1|o1 b|o1 b|os].
      6: exact (link_held_side κ (Some N) n Vl Pl VN X W Ξ T pc N s e os e' o0 eq_refl HS He Hst Ho Nc).
      all: destruct (hk_redex Hk s o0 Hw0 (or_intror (notlink_at pc s e _ e' He Hst (λ x, x)))) as [en En];
        by eapply elem_of_dom_2. }
    apply elem_of_dom in Hd0 as [[t en] E0].
    assert (mproj (hifc pc.1 Ξ) !! o0 = Some en.1) as L.
    { unfold mproj. rewrite lookup_fmap, lookup_hifc by done. by rewrite E0. }
    specialize (Heq o0). rewrite L in Heq. destruct (Σ !! o0) as [y|] eqn:ES; [by eapply elem_of_dom_2|inversion Heq]. }
  assert (h o = h o0) as E.
  { apply R0. destruct Hp0 as [Hp0|Hp0]; [by left|right; right; exact Hp0]. }
  destruct Hok as (_ & Hinj & _). assert (o0 = o) as -> by (apply Hinj; [exact Hp0|right; exact Hc|by symmetry]).
  exact Hw0.
Qed.

Lemma thread_fwd (R : cend → cend → Prop) e e' a α α' f' : crel R e e' → act e = Some a → offers a α →
  tstep e' α' f' → lmatch R α α' → ∃ f, tstep e α f ∧ crel R f f'.
Proof.
  intros Hc Ha Ho Hs Hl. destruct (act_offer e a α Ha Ho) as [f Hf]. exists f. split; [done|].
  by eapply crel_tstep.
Qed.

(** A thread with a redex steps. *)
Lemma act_some_step e a : act e = Some a → ∃ α f, tstep e α f.
Proof.
  intros Ha. destruct a as [| | |v|o|o v|o|o1 o2|o i|o|od8].
  - destruct (act_offer e _ LBeta Ha I) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ LForce Ha I) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LNew ""%string) Ha I) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LSpawn v) Ha eq_refl) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LSess (SRecv o EUnit)) Ha) as [f Hf]; [split; [done|constructor]|]. by eexists _, f.
  - destruct (act_offer e _ (LSess (SSend o v)) Ha (conj eq_refl eq_refl)) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LSess (SClose o)) Ha eq_refl) as [f Hf]. by eexists _, f.
  - destruct (act_offer e (ALink o1 o2) (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LSess (SSel o i)) Ha (conj eq_refl eq_refl)) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LSess (SBra o false)) Ha eq_refl) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LDiscard od8) Ha eq_refl) as [f Hf]. by eexists _, f.
Qed.

(** A related thread of a thread that steps steps. *)
Lemma crel_busy (R : cend → cend → Prop) e e' α f : crel R e e' → tstep e α f → ∃ α' f', tstep e' α' f'.
Proof.
  intros Hc Hs. destruct (act_step _ _ _ Hs) as (a & Ha & _).
  destruct (crel_act R e e' Hc) as [[E _]|(a0 & a' & E & Ha' & _)]; [congruence|].
  exact (act_some_step e' a' Ha').
Qed.

Lemma crel_emap2 (R R' : cend → cend → Prop) g g' e e' :
  (∀ o o', o ∈ fends e → R o o' → R' (g o) (g' o')) → crel R e e' → crel R' (emap g e) (emap g' e').
Proof.
  intros H Hc. induction Hc; simpl in *; constructor;
    first [apply H; [set_solver|done]
          |apply IHHc; intros; apply H; [set_solver|done]
          |apply IHHc1; intros; apply H; [set_solver|done]
          |apply IHHc2; intros; apply H; [set_solver|done]
          |apply IHHc3; intros; apply H; [set_solver|done]].
Qed.

Lemma mrel_emap2 (R R' : cend → cend → Prop) g g' M M' :
  (∀ e o o', (∃ i, M !! i = Some e) → o ∈ fends e → R o o' → R' (g o) (g' o')) →
  mrel R M M' → mrel R' (emap g <$> M) (emap g' <$> M').
Proof.
  intros H Hm i. rewrite !lookup_fmap. specialize (Hm i). destruct (M !! i) eqn:E, (M' !! i); simpl; try done.
  apply (crel_emap2 R); [|done]. intros o o' Ho. apply (H e); eauto.
Qed.

Lemma mrel_mono_in (R R' : cend → cend → Prop) M M' :
  (∀ e o o', (∃ i, M !! i = Some e) → o ∈ fends e → R o o' → R' o o') → mrel R M M' → mrel R' M M'.
Proof.
  intros H Hm. rewrite <-(fmap_emap_id M), <-(fmap_emap_id M'). apply (mrel_emap2 R R' id id); [|done].
  intros e o o' He Ho. apply (H e); eauto.
Qed.

(** Lookups after a receive (as compat/ConnectSplit.v, which comes later). *)
Lemma recv_env_lookup' (Σ Θ2 : senv) o v :
  ifc_matches Σ Θ2 →
  recv_env Σ Θ2 !! o = Some v ↔
    (Σ !! o = Some v ∧ edual o ∉ dom Θ2) ∨
    (Θ2 !! o = Some v ∧ edual o ∉ dom Σ ∧ edual o ∉ dom Θ2).
Proof.
  intros [Hok _]. unfold recv_env. rewrite lookup_union_Some_raw, !map_lookup_filter_Some, map_lookup_filter_None.
  simpl. split.
  - intros [[A B]|[_ C]]; [by left|by right].
  - intros [[A B]|[A B]].
    + by left.
    + right. split; [|done]. left.
      apply not_elem_of_dom. apply Hok. by eapply elem_of_dom_2.
Qed.

Lemma closed_elem' (Σ Θ2 : senv) c :
  c ∈ ifc_closed Σ Θ2 ↔ ∃ o, o ∈ dom Θ2 ∧ ech o = c ∧ (edual o ∈ dom Σ ∨ edual o ∈ dom Θ2).
Proof.
  unfold ifc_closed. rewrite elem_of_map. split.
  - intros (o & -> & Ho). apply elem_of_filter in Ho as [A B]. eauto.
  - intros (o & A & <- & B). exists o. split; [done|]. by apply elem_of_filter.
Qed.

(** ** The held ends along a map of ends

    The update of an event, renamed by a map h injective on the held
    ends, is the update of the renamed event (the relabelling of
    relation/MPClosure.v, for ends). *)

Section gren_held.
  Implicit Types (Ξ : held) (h : cend → cend).

  Lemma gren_lookup_iff {Y} h (m : gmap cend Y) k v : kinj h m → gren h m !! k = Some v ↔ ∃ o, k = h o ∧ m !! o = Some v.
  Proof. intros Hk. split; [apply gren_lookup_inv|]. intros (o & -> & Ho). by apply gren_lookup. Qed.

  Lemma kinj_set_map h Ξ (A : gset cend) o : kinj h Ξ → A ⊆ dom Ξ → o ∈ dom Ξ → h o ∈ (set_map h A : gset cend) ↔ o ∈ A.
  Proof.
    intros Hk HA Ho. rewrite elem_of_map. split; [intros (x & Ex & Hx)|intros Hx; by exists o].
    assert (x ∈ dom Ξ) as [v1 V1]%elem_of_dom by (by apply HA). apply elem_of_dom in Ho as [v2 V2].
    by rewrite (Hk o x v2 v1 V2 V1 Ex).
  Qed.

  Lemma holds_gren h Ξ i o : kinj h Ξ → holds Ξ i o → holds (gren h Ξ) i (h o).
  Proof. intros Hk [en E]. exists en. by apply gren_lookup. Qed.

  Lemma holds_dom Ξ i o : holds Ξ i o → o ∈ dom Ξ.
  Proof. intros [en E]. by eapply elem_of_dom_2. Qed.

  Lemma hpt_gren h Ξ o : kinj h Ξ → o ∈ dom Ξ → hpt (gren h Ξ) (h o) = hpt Ξ o.
  Proof.
    intros Hk Ho. apply elem_of_dom in Ho as [he E]. unfold hpt. by rewrite (gren_lookup h Ξ o he Hk E), E.
  Qed.

  Lemma hlow_dom i X Ξ Ξ' : hlow i X Ξ Ξ' → dom Ξ' = dom Ξ.
  Proof. by intros (? & _). Qed.

  Lemma hlow_gren h i X Ξ Ξ' : kinj h Ξ → X ⊆ dom Ξ → hlow i X Ξ Ξ' → hlow i (set_map h X) (gren h Ξ) (gren h Ξ').
  Proof.
    intros Hk HX (Hd & Hkp & Hdec).
    assert (kinj h Ξ') as Hk' by (apply (kinj_dom h Ξ); [by rewrite Hd|done]).
    split_and!.
    - rewrite !gren_dom by done. by rewrite Hd.
    - intros k he Hl Hc. destruct (gren_lookup_inv _ _ _ _ Hl) as (o & -> & Ho).
      apply gren_lookup; [done|]. apply (Hkp o he Ho). destruct Hc as [Hc|Hc]; [by left|right].
      apply (kinj_set_map h Ξ X o Hk HX); [by eapply elem_of_dom_2|done].
    - intros k en Hl HkX HkM. destruct (gren_lookup_inv _ _ _ _ Hl) as (o & -> & Ho).
      assert (o ∉ X) as HoX by (intros HoX; apply HkX; by apply elem_of_map_2).
      destruct (Hdec o en Ho HoX ltac:(set_solver)) as [H1 H2]. split.
      + intros Hid. apply gren_lookup; [done|]. by apply H1.
      + intros Hid. destruct (H2 Hid) as (a' & E' & Ha). exists a'. split; [|done]. by apply gren_lookup.
  Qed.

  Lemma hmove_gren h i j A Ξ Ξ' : kinj h Ξ → A ⊆ dom Ξ → hmove i j A Ξ Ξ' →
    hmove i j (set_map h A) (gren h Ξ) (gren h Ξ').
  Proof.
    intros Hk HA (Hd & Hkp & Hmv).
    assert (kinj h Ξ') as Hk' by (apply (kinj_dom h Ξ); [by rewrite Hd|done]).
    split_and!.
    - rewrite !gren_dom by done. by rewrite Hd.
    - intros k he Hl Hc. destruct (gren_lookup_inv _ _ _ _ Hl) as (o & -> & Ho).
      apply gren_lookup; [done|]. apply (Hkp o he Ho). intros HoA. apply Hc. by apply elem_of_map_2.
    - intros k en Hc Hl. destruct (gren_lookup_inv _ _ _ _ Hl) as (o & -> & Ho).
      assert (o ∈ A) as HoA by (apply (kinj_set_map h Ξ A o Hk HA); [by eapply elem_of_dom_2|done]).
      destruct (Hmv o en HoA Ho) as (a' & E' & Ha). exists a'. split; [|done]. by apply gren_lookup.
  Qed.

  Lemma lookup_hown (A : gset cend) j Ξ o :
    hown A j Ξ !! o = (λ he : hentry, if decide (o ∈ A) then (j, he.2) else he) <$> Ξ !! o.
  Proof. unfold hown. rewrite map_lookup_imap. by destruct (Ξ !! o). Qed.

  Lemma dom_hown (A : gset cend) j Ξ : dom (hown A j Ξ) = dom Ξ.
  Proof.
    apply set_eq. intros o. rewrite !elem_of_dom, lookup_hown. destruct (Ξ !! o); simpl; split; intros [? ?]; eauto; done.
  Qed.

  Lemma hown_gren h (A : gset cend) j Ξ : kinj h Ξ → A ⊆ dom Ξ →
    gren h (hown A j Ξ) = hown (set_map h A) j (gren h Ξ).
  Proof.
    intros Hk HA. assert (kinj h (hown A j Ξ)) as Hk' by (apply (kinj_dom h Ξ); [by rewrite dom_hown|done]).
    apply map_eq. intros k. apply option_eq. intros he.
    rewrite (gren_lookup_iff h _ k he Hk'), lookup_hown, fmap_Some. split.
    - intros (o & -> & Ho). rewrite lookup_hown, fmap_Some in Ho. destruct Ho as (he0 & E0 & ->).
      exists he0. split; [by apply gren_lookup|].
      rewrite (decide_ext (h o ∈ (set_map h A : gset cend)) (o ∈ A)); [done|]. apply (kinj_set_map h Ξ A o Hk HA). by eapply elem_of_dom_2.
    - intros (he0 & E0 & ->). destruct (gren_lookup_inv _ _ _ _ E0) as (o & -> & Ho).
      exists o. split; [done|]. rewrite lookup_hown, Ho. simpl. f_equal.
      rewrite (decide_ext (h o ∈ (set_map h A : gset cend)) (o ∈ A)); [done|]. apply (kinj_set_map h Ξ A o Hk HA). by eapply elem_of_dom_2.
  Qed.

  Lemma gren_filter_notin h (Ξ : held) (A : gset cend) : kinj h Ξ → A ⊆ dom Ξ →
    gren h (filter (λ oe : cend * hentry, oe.1 ∉ A) Ξ) = filter (λ oe : cend * hentry, oe.1 ∉ (set_map h A : gset cend)) (gren h Ξ).
  Proof.
    intros Hk HA. assert (kinj h (filter (λ oe : cend * hentry, oe.1 ∉ A) Ξ)) as Hk'
      by (apply (kinj_dom h Ξ); [apply dom_filter_subseteq|done]).
    apply map_eq. intros k. apply option_eq. intros he.
    rewrite (gren_lookup_iff h _ k he Hk'), map_lookup_filter_Some, (gren_lookup_iff h _ k he Hk). simpl. split.
    - intros (o & -> & Ho). apply map_lookup_filter_Some in Ho as [Ho HoA]. simpl in HoA. split; [eauto|].
      rewrite (kinj_set_map h Ξ A o Hk HA); [done|by eapply elem_of_dom_2].
    - intros [(o & -> & Ho) HoA]. exists o. split; [done|]. apply map_lookup_filter_Some. split; [done|]. simpl.
      rewrite <-(kinj_set_map h Ξ A o Hk HA); [done|by eapply elem_of_dom_2].
  Qed.

  Lemma hlinkok_gren h i o1 o2 Ξ : kinj h Ξ → hlinkok i o1 o2 Ξ → hlinkok i (h o1) (h o2) (gren h Ξ).
  Proof.
    intros Hk (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & H). exists S1, S2, x, a1, m1, a2, m2.
    split_and!; [by apply gren_lookup|by apply gren_lookup|apply H..].
  Qed.

  Lemma hlinkok_dom i o1 o2 Ξ : hlinkok i o1 o2 Ξ → o1 ∈ dom Ξ ∧ o2 ∈ dom Ξ.
  Proof. intros (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & _). split; by eapply elem_of_dom_2. Qed.

  Lemma hsty1_gren h o S Ξ : kinj h Ξ → o ∈ dom Ξ → gren h (hsty1 o S Ξ) = hsty1 (h o) S (gren h Ξ).
  Proof.
    intros Hk Ho. pose proof Ho as [v Hv]%elem_of_dom. unfold hsty1.
    set (f := λ he : hentry, (he.1, ((S, he.2.1.2), he.2.2))).
    assert (kinj h (alter f o Ξ)) as Hk' by (apply (kinj_dom h Ξ); [by rewrite dom_alter_L|done]).
    apply map_eq. intros k. destruct (decide (k = h o)) as [->|Nk].
    - rewrite lookup_alter_eq, (gren_lookup h Ξ o v Hk Hv). simpl.
      apply (gren_lookup h _ o); [done|]. by rewrite lookup_alter_eq, Hv.
    - rewrite lookup_alter_ne by (by apply not_eq_sym). apply option_eq. intros he.
      rewrite (gren_lookup_iff h _ k he Hk'), (gren_lookup_iff h _ k he Hk).
      split; intros (u & -> & Hu); exists u; (split; [done|]).
      + rewrite lookup_alter_ne in Hu; [done|]. intros ->. congruence.
      + rewrite lookup_alter_ne; [done|]. intros ->. congruence.
  Qed.

  Lemma gren_arrive h (i : nat) (Ψin : menv) : kinj h Ψin →
    gren h ((λ en : mentry, (i, en)) <$> Ψin) = (λ en : mentry, (i, en)) <$> mren h Ψin.
  Proof. intros Hk. by apply gren_fmap. Qed.
End gren_held.
Lemma senv_eqv_of_eq (Θ Θ' : senv) : Θ = Θ' → senv_eqv Θ Θ'.
Proof. intros ->. apply senv_eqv_refl. Qed.
Lemma qfuse_conv h D Σ Σ' p q : senv_eqv Σ Σ' → qfuse h D Σ' p q → qfuse h D Σ p q.
Proof.
  intros HΣ (Hh & Eq & Hm). split_and!; [by eapply fuse_ok_conv|done|].
  eapply mrel_mono; [|exact Hm]. intros e e'. apply crel_mono. intros o o' _ H Ho. apply H.
  unfold hrel in *. by rewrite <-!(senv_eqv_dom _ _ HΣ).
Qed.

(** The protocols and points of the held ends. *)
Definition hfst (Ξ : held) : gmap cend (sty * point) := (λ he : hentry, he.2.1) <$> Ξ.

Lemma mproj_hifc_hfst C Ξ : mproj (hifc C Ξ) = filter (λ oe : cend * (sty * point), ech oe.1 ∉ C) (hfst Ξ).
Proof.
  apply map_eq. intros o. rewrite lookup_mproj. unfold hfst.
  destruct (decide (ech o ∈ C)) as [Hc|Hc].
  - rewrite (proj2 (lookup_hifc_None C Ξ o) (or_introl Hc)). symmetry. apply map_lookup_filter_None. right.
    intros x _. simpl. by intros [].
  - rewrite lookup_hifc by done. destruct (Ξ !! o) as [he|] eqn:E; simpl.
    + symmetry. apply map_lookup_filter_Some. rewrite lookup_fmap, E. by split.
    + symmetry. apply map_lookup_filter_None. left. by rewrite lookup_fmap, E.
Qed.

Lemma hfst_hlow i X Ξ Ξ' : hlow i X Ξ Ξ' → hfst Ξ' = hfst Ξ.
Proof.
  intros (Hd & Hk & Hdec). apply map_eq. intros o. unfold hfst. rewrite !lookup_fmap.
  destruct (Ξ !! o) as [[t en]|] eqn:E.
  - destruct (decide (t = i ∧ o ∉ X)) as [[-> HX]|Hn].
    + destruct (Hdec o en E HX ltac:(set_solver)) as [H1 H2].
      destruct (decide (idle en.1.1)) as [Hid|Hid]; [by rewrite (H1 Hid)|].
      destruct (H2 Hid) as (a' & E' & _). by rewrite E'.
    + rewrite (Hk o (t, en) E); [done|]. simpl. destruct (decide (t = i)) as [->|Ht]; [right|by left].
      destruct (decide (o ∈ X)); tauto.
  - assert (o ∉ dom Ξ') as Ho by (rewrite Hd; by apply not_elem_of_dom).
    apply not_elem_of_dom in Ho. by rewrite Ho.
Qed.

Lemma hfst_hmove i j A Ξ Ξ' : (∀ e, e ∈ A → holds Ξ i e) → hmove i j A Ξ Ξ' → hfst Ξ' = hfst Ξ.
Proof.
  intros HA (Hd & Hk & Hmv). apply map_eq. intros o. unfold hfst. rewrite !lookup_fmap.
  destruct (decide (o ∈ A)) as [HoA|HoA].
  - destruct (HA o HoA) as [en E]. destruct (Hmv o en HoA E) as (a' & E' & _). by rewrite E, E'.
  - destruct (Ξ !! o) as [he|] eqn:E; [by rewrite (Hk o he E HoA)|].
    assert (o ∉ dom Ξ') as Ho by (rewrite Hd; by apply not_elem_of_dom).
    apply not_elem_of_dom in Ho. by rewrite Ho.
Qed.

Lemma hfst_hown A j Ξ : hfst (hown A j Ξ) = hfst Ξ.
Proof.
  apply map_eq. intros o. unfold hfst. rewrite !lookup_fmap, lookup_hown.
  destruct (Ξ !! o); simpl; [|done]. by case_decide.
Qed.

Lemma lookup_hfst (Ξ : held) o : hfst Ξ !! o = (λ he : hentry, he.2.1) <$> Ξ !! o.
Proof. unfold hfst. by rewrite lookup_fmap. Qed.

Lemma lookup_mproj_hifc C (Ξ : held) o :
  mproj (hifc C Ξ) !! o = if decide (ech o ∈ C) then None else hfst Ξ !! o.
Proof.
  rewrite mproj_hifc_hfst. case_decide as Hc.
  - apply map_lookup_filter_None. right. intros x _. simpl. by intros [].
  - destruct (hfst Ξ !! o) as [v|] eqn:E.
    + apply map_lookup_filter_Some. by split.
    + apply map_lookup_filter_None. by left.
Qed.

Lemma mproj_hifc_eq C C' (Ξ Ξ' : held) :
  (∀ o, (if decide (ech o ∈ C) then None else hfst Ξ !! o) = (if decide (ech o ∈ C') then None else hfst Ξ' !! o)) →
  mproj (hifc C Ξ) = mproj (hifc C' Ξ').
Proof. intros H. apply map_eq. intros o. by rewrite !lookup_mproj_hifc. Qed.

Lemma mproj_hifc_ins_restr C (Ξ : held) o he : ech o ∈ C → mproj (hifc C (<[o := he]> Ξ)) = mproj (hifc C Ξ).
Proof.
  intros Ho. apply mproj_hifc_eq. intros o'. rewrite !lookup_hfst. case_decide as Hc; [done|].
  rewrite lookup_insert_ne; [done|]. by intros ->.
Qed.

Lemma mproj_hifc_del_restr C (Ξ : held) o : ech o ∈ C → mproj (hifc C (delete o Ξ)) = mproj (hifc C Ξ).
Proof.
  intros Ho. apply mproj_hifc_eq. intros o'. rewrite !lookup_hfst. case_decide as Hc; [done|].
  rewrite lookup_delete_ne; [done|]. by intros ->.
Qed.

Lemma mproj_hifc_hfst_eq C (Ξ Ξ' : held) : hfst Ξ = hfst Ξ' → mproj (hifc C Ξ) = mproj (hifc C Ξ').
Proof. intros H. by rewrite !mproj_hifc_hfst, H. Qed.

(** Entries on restricted channels leave the interface unchanged. *)
Lemma mproj_hifc_union_restr C (A B : held) : (∀ k, k ∈ dom B → ech k ∈ C) →
  mproj (hifc C (A ∪ B)) = mproj (hifc C A).
Proof.
  intros H. apply mproj_hifc_eq. intros k. destruct (decide (ech k ∈ C)) as [|Nk]; [done|].
  rewrite !lookup_hfst, lookup_union_l; [done|]. apply not_elem_of_dom. intros Z. by apply Nk, H.
Qed.

Lemma mproj_hifc_delete C (Ξ : held) o : mproj (hifc C (delete o Ξ)) = delete o (mproj (hifc C Ξ)).
Proof.
  apply map_eq. intros k. rewrite lookup_mproj_hifc. destruct (decide (k = o)) as [->|Nk].
  - rewrite lookup_delete_eq. case_decide; [done|]. by rewrite lookup_hfst, lookup_delete_eq.
  - rewrite lookup_delete_ne by (by apply not_eq_sym). rewrite lookup_mproj_hifc. case_decide; [done|].
    rewrite !lookup_hfst. by rewrite lookup_delete_ne by (by apply not_eq_sym).
Qed.

(** ** Forgetting the protocols of channels that become restricted

    [hforget K] (relation/Relation.v) drops the idle ends of the channels
    K and puts the others at [sres]. It commutes with the updates that
    keep the protocols. *)
Section hforget_facts.
  Implicit Types (Ξ : held) (K : gset chan).

  Lemma hforget_insert K Ξ o he : ech o ∉ K → hforget K (<[o := he]> Ξ) = <[o := he]> (hforget K Ξ).
  Proof.
    intros Ho. apply map_eq. intros k. rewrite lookup_hforget. destruct (decide (k = o)) as [->|Nk].
    - rewrite !lookup_insert_eq. simpl. by rewrite decide_False.
    - rewrite !lookup_insert_ne by done. by rewrite lookup_hforget.
  Qed.

  Lemma hforget_insert_sres K Ξ o t x fm : hforget K (<[o := (t, ((sres, x), fm))]> Ξ) = <[o := (t, ((sres, x), fm))]> (hforget K Ξ).
  Proof.
    apply map_eq. intros k. rewrite lookup_hforget. destruct (decide (k = o)) as [->|Nk].
    - rewrite !lookup_insert_eq. simpl. pose proof sres_live. by repeat case_decide.
    - rewrite !lookup_insert_ne by done. by rewrite lookup_hforget.
  Qed.

  Lemma hforget_delete K Ξ o : hforget K (delete o Ξ) = delete o (hforget K Ξ).
  Proof.
    apply map_eq. intros k. rewrite lookup_hforget. destruct (decide (k = o)) as [->|Nk].
    - by rewrite !lookup_delete_eq.
    - rewrite !lookup_delete_ne by done. by rewrite lookup_hforget.
  Qed.

  Lemma hforget_filter_key K Ξ (P : cend * hentry → Prop) `{∀ x, Decision (P x)} :
    (∀ o he he', P (o, he) ↔ P (o, he')) → hforget K (filter P Ξ) = filter P (hforget K Ξ).
  Proof.
    intros HP. apply map_eq. intros k. rewrite lookup_hforget, !map_lookup_filter, lookup_hforget.
    destruct (Ξ !! k) as [he|]; simpl; [|done].
    destruct (decide (P (k, he))) as [Hp|Hp].
    - rewrite option_guard_True by done. simpl. repeat case_decide; simpl; try done;
        rewrite option_guard_True; first [done|by apply (HP k he)].
    - rewrite option_guard_False by done. simpl. repeat case_decide; simpl; try done;
        rewrite option_guard_False; first [done|by rewrite <-(HP k he)].
  Qed.

  Lemma hforget_hrel K C Ξ Ξ' : Relation.hrel C Ξ Ξ' → Relation.hrel C (hforget K Ξ) (hforget K Ξ').
  Proof.
    intros (R & HR & ->). exists R. split; [done|]. apply hforget_filter_key. intros; simpl; tauto.
  Qed.

  Lemma hforget_hforget K K' Ξ : hforget K (hforget K' Ξ) = hforget (K ∪ K') Ξ.
  Proof.
    apply map_eq. intros k. rewrite !lookup_hforget. destruct (Ξ !! k) as [he|]; simpl; [|done].
    pose proof sres_live. repeat case_decide; simpl; try done; try set_solver; repeat case_decide; simpl; done.
  Qed.

  Lemma hforget_hown K A j Ξ : hforget K (hown A j Ξ) = hown A j (hforget K Ξ).
  Proof.
    apply map_eq. intros k. rewrite lookup_hforget, !lookup_hown, lookup_hforget.
    destruct (Ξ !! k) as [he|]; simpl; [|done]. by repeat case_decide.
  Qed.

  Lemma dom_hforget_hfst K Ξ Ξ' : hfst Ξ = hfst Ξ' → dom (hforget K Ξ) = dom (hforget K Ξ').
  Proof.
    intros Hf. apply set_eq. intros o. rewrite !elem_of_dom, !lookup_hforget.
    pose proof (f_equal (λ m, m !! o) Hf) as E. simpl in E. rewrite !lookup_hfst in E.
    destruct (Ξ !! o) as [he|], (Ξ' !! o) as [he'|]; simpl in E |- *; try done.
    injection E as E. rewrite E. by repeat case_decide.
  Qed.

  Lemma hforget_lookup_keep K Ξ Ξ' o he he0 : hforget K Ξ !! o = Some he → Ξ !! o = Some he0 →
    Ξ' !! o = Some he0 → hforget K Ξ' !! o = Some he.
  Proof. intros E E0 E0'. rewrite lookup_hforget in E |- *. by rewrite E0 in E; rewrite E0'. Qed.

  Lemma hlow_hforget K i X Ξ Ξ' : hlow i X Ξ Ξ' → hlow i X (hforget K Ξ) (hforget K Ξ').
  Proof.
    intros HL. pose proof (hfst_hlow _ _ _ _ HL) as Hf. destruct HL as (Hd & Hk & Hdec). split_and!.
    - symmetry. by apply dom_hforget_hfst.
    - intros o he E Hc. apply hforget_lookup_Some in E as (he0 & E0 & Hc0).
      assert (he.1 = he0.1) as Et by (destruct Hc0 as [[_ ->]|(_ & _ & ->)]; done).
      apply (hforget_lookup_keep K Ξ Ξ' o he he0); [apply hforget_lookup_Some; eauto|done|].
      apply Hk; [done|]. by rewrite <-Et.
    - intros o en E Ho _. apply hforget_lookup_Some in E as ([t0 en0] & E0 & [[HK [= <- <-]]|(HK & Hid & [= <- ->])]).
      + destruct (Hdec o en E0 Ho ltac:(set_solver)) as [D1 D2]. split.
        * intros Hi. rewrite hforget_lookup_ifc by done. by apply D1.
        * intros Hi. destruct (D2 Hi) as (a' & E' & Ha). exists a'. rewrite hforget_lookup_ifc by done. done.
      + split; [simpl; intros Hi; by apply sres_live in Hi|]. intros _.
        destruct (Hdec o en0 E0 Ho ltac:(set_solver)) as [_ D2]. destruct (D2 Hid) as (a' & E' & Ha).
        exists a'. split; [|done]. apply hforget_lookup_Some. eexists. split; [exact E'|]. right. by split_and!.
  Qed.

  Lemma hfst_hmove' i j A Ξ Ξ' : (∀ e, e ∈ A → e ∈ dom Ξ → holds Ξ i e) → hmove i j A Ξ Ξ' → hfst Ξ' = hfst Ξ.
  Proof.
    intros HA (Hd & Hk & Hmv). apply map_eq. intros o. unfold hfst. rewrite !lookup_fmap.
    destruct (Ξ !! o) as [he|] eqn:E.
    - destruct (decide (o ∈ A)) as [HoA|HoA].
      + destruct (HA o HoA (elem_of_dom_2 _ _ _ E)) as [en E1]. rewrite E in E1. injection E1 as ->.
        destruct (Hmv o en HoA E) as (a' & E' & _). by rewrite E'.
      + by rewrite (Hk o he E HoA).
    - assert (o ∉ dom Ξ') as Ho by (rewrite Hd; by apply not_elem_of_dom).
      apply not_elem_of_dom in Ho. by rewrite Ho.
  Qed.

  Lemma hmove_hforget K i j A Ξ Ξ' : (∀ e, e ∈ A → e ∈ dom Ξ → holds Ξ i e) → hmove i j A Ξ Ξ' →
    hmove i j A (hforget K Ξ) (hforget K Ξ').
  Proof.
    intros HA HM. pose proof (hfst_hmove' _ _ _ _ _ HA HM) as Hf. destruct HM as (Hd & Hk & Hmv). split_and!.
    - symmetry. by apply dom_hforget_hfst.
    - intros o he E Ho. apply hforget_lookup_Some in E as (he0 & E0 & Hc0).
      apply (hforget_lookup_keep K Ξ Ξ' o he he0); [apply hforget_lookup_Some; eauto|done|]. by apply Hk.
    - intros o en Ho E. apply hforget_lookup_Some in E as ([t0 en0] & E0 & [[HK [= <- <-]]|(HK & Hid & [= <- ->])]).
      + destruct (Hmv o en Ho E0) as (a' & E' & Ha). exists a'. rewrite hforget_lookup_ifc by done. done.
      + destruct (Hmv o en0 Ho E0) as (a' & E' & Ha). exists a'. split.
        * apply hforget_lookup_Some. eexists. split; [exact E'|]. right. by split_and!.
        * destruct Ha as [[Hi _]|Ha]; [done|by right].
  Qed.

  Lemma holds_hforget_l K Ξ i o : holds (hforget K Ξ) i o → holds Ξ i o.
  Proof.
    intros [en (he0 & E0 & [[_ <-]|(_ & _ & [= -> _])])%hforget_lookup_Some]; [by exists en|].
    destruct he0. by eexists.
  Qed.

  Lemma holds_hforget_r K Ξ i o : holds Ξ i o → o ∈ dom (hforget K Ξ) → holds (hforget K Ξ) i o.
  Proof.
    intros [en E] [he' Hh]%elem_of_dom. exists he'.2. rewrite Hh.
    apply hforget_lookup_Some in Hh as (he0 & E0 & Hc). rewrite E in E0. injection E0 as <-.
    destruct Hc as [[_ ->]|(_ & _ & ->)]; done.
  Qed.

  Lemma gren_hforget h K K' Ξ : kinj h Ξ → (∀ o, o ∈ dom Ξ → ech (h o) ∈ K ↔ ech o ∈ K') →
    hforget K (gren h Ξ) = gren h (hforget K' Ξ).
  Proof.
    intros Hk HK. assert (kinj h (hforget K' Ξ)) as Hk' by (apply (kinj_dom h Ξ); [apply dom_hforget|done]).
    apply map_eq. intros k. apply option_eq. intros he.
    rewrite hforget_lookup_Some, (gren_lookup_iff h _ k he Hk'). split.
    - intros (he0 & E0 & Hc). destruct (gren_lookup_inv _ _ _ _ E0) as (o & -> & Eo).
      pose proof (HK o (elem_of_dom_2 _ _ _ Eo)) as HKo.
      exists o. split; [done|]. apply hforget_lookup_Some. exists he0. split; [done|].
      destruct Hc as [[A B]|(A & B & C)]; [left; split; [by rewrite <-HKo|done]|right; split_and!; [by apply HKo|done|done]].
    - intros (o & -> & Eo). apply hforget_lookup_Some in Eo as (he0 & E0 & Hc).
      pose proof (HK o (elem_of_dom_2 _ _ _ E0)) as HKo.
      exists he0. split; [by apply gren_lookup|].
      destruct Hc as [[A B]|(A & B & C)]; [left; split; [by rewrite HKo|done]|right; split_and!; [by apply HKo|done|done]].
  Qed.

  Lemma hforget_union_disj K (A B : held) : A ##ₘ B → hforget K (A ∪ B) = hforget K A ∪ hforget K B.
  Proof.
    intros Hdj. apply map_eq. intros k. rewrite lookup_hforget, !lookup_union, !lookup_hforget.
    destruct (A !! k) as [a|] eqn:EA, (B !! k) as [b|] eqn:EB; simpl; try done.
    - exfalso. by apply (proj1 (map_disjoint_spec A B) Hdj k a b).
    - by repeat case_decide.
    - by repeat case_decide.
  Qed.

  Lemma hforget_mono K K' Ξ : K ⊆ K' → hforget K' (hforget K Ξ) = hforget K' Ξ.
  Proof. intros HK. rewrite hforget_hforget. f_equal. set_solver. Qed.

  Lemma hforget_lookup_ext K K' Ξ k : (ech k ∈ K ↔ ech k ∈ K') → hforget K Ξ !! k = hforget K' Ξ !! k.
  Proof.
    intros HK. rewrite !lookup_hforget. destruct (Ξ !! k); simpl; [|done].
    destruct (decide (ech k ∈ K)) as [A|A], (decide (ech k ∈ K')) as [B|B]; try done; naive_solver.
  Qed.
End hforget_facts.

(** The renamed updates of the events. *)
(** A decrement of the renamed held ends is the renaming of a decrement
    of the held ends. *)
Lemma hlow_gren_back h i X (Ξ Ξ1q : held) : kinj h Ξ → X ⊆ dom Ξ →
  hlow i (set_map h X) (gren h Ξ) Ξ1q → ∃ Ξ1, hlow i X Ξ Ξ1 ∧ gren h Ξ1 = Ξ1q.
Proof.
  intros Hk HX (Hd & Hkp & Hdec).
  set (Ξ1 := map_imap (λ (u : cend) (he : hentry), Some (default he (Ξ1q !! h u))) Ξ).
  assert (∀ u, Ξ1 !! u = (λ he, default he (Ξ1q !! h u)) <$> Ξ !! u) as L1.
  { intros u. unfold Ξ1. rewrite map_lookup_imap. by destruct (Ξ !! u). }
  assert (∀ u he, Ξ !! u = Some he → ∃ he', Ξ1q !! h u = Some he') as Hq.
  { intros u he E. apply elem_of_dom. rewrite Hd, gren_dom by done. apply elem_of_map_2. by eapply elem_of_dom_2. }
  assert (∀ u he, Ξ !! u = Some he → Ξ1 !! u = Ξ1q !! h u) as L1'.
  { intros u he E. destruct (Hq u he E) as [he' E']. rewrite L1, E, E'. done. }
  assert (dom Ξ1 = dom Ξ) as D1.
  { apply set_eq. intros u. rewrite !elem_of_dom, L1. destruct (Ξ !! u); simpl; split; intros [? ?]; eauto; done. }
  assert (kinj h Ξ1) as Hk1 by (apply (kinj_dom h Ξ); [by rewrite D1|done]).
  exists Ξ1. split; [split_and!|].
  - exact D1.
  - intros o he E Hc. rewrite (L1' o he E). apply (Hkp (h o) he); [by apply gren_lookup|].
    destruct Hc as [Hc|Hc]; [by left|right; by apply elem_of_map_2].
  - intros o en E HoX _. rewrite (L1' o _ E).
    assert (h o ∉ (set_map h X : gset cend)) as HoX'.
    { rewrite (kinj_set_map h Ξ X o Hk HX); [done|by eapply elem_of_dom_2]. }
    exact (Hdec (h o) en (gren_lookup h Ξ o _ Hk E) HoX' (not_elem_of_empty _)).
  - apply map_eq. intros k. apply option_eq. intros he. rewrite (gren_lookup_iff h Ξ1 k he Hk1). split.
    + intros (o & -> & Ho). rewrite L1 in Ho. apply fmap_Some in Ho as (he0 & E0 & ->).
      destruct (Hq o he0 E0) as [he' E']. rewrite E'. done.
    + intros E. assert (k ∈ dom (gren h Ξ)) as Hkd by (rewrite <-Hd; by eapply elem_of_dom_2).
      rewrite gren_dom in Hkd by done. apply elem_of_map in Hkd as (o & -> & Ho). apply elem_of_dom in Ho as [he0 E0].
      exists o. split; [done|]. by rewrite (L1' o he0 E0).
Qed.

(** Lookups in a held map with arrivals. *)
Lemma lookup_arrive_l (Ξ1 : held) (i : nat) (Ψ : menv) k :
  Ψ !! k = None → (Ξ1 ∪ ((λ en : mentry, (i, en)) <$> Ψ)) !! k = Ξ1 !! k.
Proof. intros E. rewrite lookup_union, lookup_fmap, E. by destruct (Ξ1 !! k). Qed.

Lemma lookup_arrive_r (Ξ1 : held) (i : nat) (Ψ : menv) k :
  Ξ1 !! k = None → (Ξ1 ∪ ((λ en : mentry, (i, en)) <$> Ψ)) !! k = (λ en : mentry, (i, en)) <$> Ψ !! k.
Proof. intros E. rewrite lookup_union, lookup_fmap, E. by destruct (Ψ !! k). Qed.

(** The interface after an offered receive (design fix X4: at mode
    [Some N] the interface equation of Q-Recv follows from [hrecv]). *)
Lemma hrecv_env K i o Ψin (Ξ Ξ' : held) C S0 x fm ξ U S :
  Ξ !! o = Some (i, ((S0, x), fm)) → unfoldS S0 = SSeq (SRcv ξ U) S → ech o ∉ C →
  hrecv K i o Ψin Ξ Ξ' → K ⊆ C ∪ ifc_closed (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin) →
  set_map ech (dom Ψin) ## C →
  ifc_matches (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin) →
  mproj (hifc (C ∪ ifc_closed (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin)) Ξ') =
    recv_env (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin).
Proof.
  intros Lo Uo No (S0' & x' & a & m & ξ' & U' & S' & Ξ1 & L & Uf & HL & _ & ->) HK Hdj Hok.
  rewrite hifc_hforget by done.
  rewrite Lo in L. injection L as E1 E2 E3. subst S0' x' fm.
  rewrite Uo in Uf. injection Uf as E1 E2 E3. subst ξ' U' S'.
  set (Σ' := <[o := (S, x⁺)]> (mproj (hifc C Ξ))). set (Θ2 := mproj Ψin).
  pose proof (hfst_hlow _ _ _ _ HL) as Hf1.
  assert (dom Ξ1 = dom Ξ) as Hd1 by (by destruct HL).
  assert (∀ u, u ∈ dom (mproj (hifc C Ξ)) ↔ ech u ∉ C ∧ u ∈ dom Ξ) as Dh by (intros u; by rewrite dom_mproj, dom_hifc).
  assert (∀ u, u ∈ dom Σ' ↔ u = o ∨ (ech u ∉ C ∧ u ∈ dom Ξ)) as DΣ'.
  { intros u. unfold Σ'. rewrite dom_insert_L, elem_of_union, elem_of_singleton, Dh. done. }
  assert (∀ u, u ∈ dom Θ2 → ech u ∉ C) as NC2.
  { intros u Hu Hc. apply (Hdj (ech u)); [|done]. apply elem_of_map_2. unfold Θ2 in Hu. by rewrite dom_mproj in Hu. }
  assert (∀ u, u ∈ dom Θ2 → u ∉ dom Ξ) as NΞ2.
  { intros u Hu Hu'. apply (proj1 Hok u Hu). apply DΣ'. right. split; [by apply NC2|done]. }
  assert (o ∈ dom Ξ) as HoΞ by (by eapply elem_of_dom_2).
  assert (∀ u, hfst Ξ !! u = None ↔ u ∉ dom Ξ) as HfN.
  { intros u. rewrite lookup_hfst, fmap_None. symmetry. apply not_elem_of_dom. }
  assert (∀ u, hfst (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1 ∪ ((λ en, (i, en)) <$> Ψin)) !! u =
    if decide (u = o) then Some (S, x⁺) else if decide (u ∈ dom Ξ) then hfst Ξ !! u else Θ2 !! u) as LF.
  { intros u. rewrite lookup_hfst, lookup_union, lookup_fmap. unfold Θ2. rewrite lookup_mproj.
    destruct (decide (u = o)) as [->|Nu].
    { rewrite lookup_insert_eq. by destruct (Ψin !! o). }
    rewrite lookup_insert_ne by (by apply not_eq_sym).
    destruct (decide (u ∈ dom Ξ)) as [Hu|Hu].
    - rewrite <-Hf1, lookup_hfst. assert (Ψin !! u = None) as ->.
      { apply not_elem_of_dom. intros A. apply (NΞ2 u); [unfold Θ2; by rewrite dom_mproj|done]. }
      by destruct (Ξ1 !! u).
    - assert (Ξ1 !! u = None) as -> by (apply not_elem_of_dom; by rewrite Hd1). by destruct (Ψin !! u). }
  assert (∀ k, Σ' !! k = if decide (k = o) then Some (S, x⁺) else if decide (ech k ∈ C) then None else hfst Ξ !! k) as LΣ'.
  { intros k. unfold Σ'. destruct (decide (k = o)) as [->|Nk]; [by rewrite lookup_insert_eq|].
    rewrite lookup_insert_ne by (by apply not_eq_sym). by rewrite lookup_mproj_hifc. }
  apply map_eq. intros k. rewrite lookup_mproj_hifc, LF. apply option_eq. intros v.
  rewrite (recv_env_lookup' Σ' Θ2 k v Hok).
  case_decide as Hin.
  - split; [done|]. intros H. exfalso. apply elem_of_union in Hin as [Hc|Hb].
    + assert (k ≠ o) as Nk by (intros ->; done).
      destruct H as [[A _]|[A _]].
      * rewrite LΣ', decide_False, decide_True in A by done. done.
      * apply (NC2 k); [by eapply elem_of_dom_2|done].
    + apply closed_elem' in Hb as (u & Hu & Eu & Hd). apply ech_eq in Eu as [<-| ->].
      * destruct H as [[A _]|[_ [B1 B2]]].
        -- apply (proj1 Hok k Hu). by eapply elem_of_dom_2.
        -- by destruct Hd.
      * rewrite edual_edual in H. destruct H as [[_ A]|[_ [_ A]]]; done.
  - assert (ech k ∉ C) as Hc by (intros A; apply Hin; by apply elem_of_union_l).
    assert (∀ u, u ∈ dom Θ2 → ech u = ech k → edual u ∉ dom Σ' ∧ edual u ∉ dom Θ2) as NRB.
    { intros u Hu Eu. split; intros A; apply Hin, elem_of_union_r, closed_elem'; exists u; eauto. }
    rewrite LΣ'. destruct (decide (k = o)) as [->|Nk].
    + split.
      * intros [=<-]. left. split; [done|]. intros A. apply (proj1 (NRB (edual o) A ltac:(by rewrite ech_edual))).
        rewrite edual_edual. apply DΣ'. by left.
      * intros [[A _]|[A _]]; [done|]. exfalso. apply (NΞ2 o); [by eapply elem_of_dom_2|done].
    + destruct (decide (ech k ∈ C)) as [|_]; [done|]. destruct (decide (k ∈ dom Ξ)) as [Hk|Hk].
      * split.
        -- intros A. left. split; [done|]. intros B. apply (proj1 (NRB (edual k) B ltac:(by rewrite ech_edual))).
           rewrite edual_edual. apply DΣ'. by right.
        -- intros [[A _]|[A _]]; [done|]. exfalso. apply (NΞ2 k); [by eapply elem_of_dom_2|done].
      * assert (hfst Ξ !! k = None) as -> by (by apply HfN). split.
        -- intros A. right. split; [done|]. apply (NRB k); [by eapply elem_of_dom_2|done].
        -- intros [[A _]|[A _]]; done.
Qed.

Section hnext_gren.
  Implicit Types (Ξ : held) (h : cend → cend).

  (** h separates the held ends from the ends of X, and the channels of
      the held ends from Cp. *)
  Definition kinjX h Ξ (X : gset cend) : Prop := ∀ o x, o ∈ dom Ξ → x ∈ X → h o = h x → o = x.
  Definition kinjC h Ξ (Cp : gset chan) : Prop := ∀ o c, o ∈ dom Ξ → c ∈ Cp → ech (h o) = gch h c → ech o = c.

  Lemma kinjX_sub h Ξ X : kinj h Ξ → X ⊆ dom Ξ → kinjX h Ξ X.
  Proof.
    intros Hk HX o x Ho Hx E. apply elem_of_dom in Ho as [v1 V1].
    assert (x ∈ dom Ξ) as [v2 V2]%elem_of_dom by set_solver. exact (Hk o x v1 v2 V1 V2 E).
  Qed.

  Lemma kinjX_union h Ξ X Y : kinjX h Ξ X → kinjX h Ξ Y → kinjX h Ξ (X ∪ Y).
  Proof. intros A B o x Ho Hx. apply elem_of_union in Hx as [Hx|Hx]; [by apply A|by apply B]. Qed.

  Lemma kinjX_dom h Ξ Ξ' X : dom Ξ' ⊆ dom Ξ → kinjX h Ξ X → kinjX h Ξ' X.
  Proof. intros Hd H o x Ho. apply H. by apply Hd. Qed.

  Lemma kinjC_dom h Ξ Ξ' C : dom Ξ' ⊆ dom Ξ → kinjC h Ξ C → kinjC h Ξ' C.
  Proof. intros Hd H o c Ho. apply H. by apply Hd. Qed.

  Lemma kinjX_set_map h Ξ X o : kinjX h Ξ X → o ∈ dom Ξ → h o ∈ (set_map h X : gset cend) ↔ o ∈ X.
  Proof.
    intros Hk Ho. rewrite elem_of_map. split; [intros (x & Ex & Hx)|intros Hx; by exists o].
    by rewrite (Hk o x Ho Hx Ex).
  Qed.

  Lemma kinj_of_inj {Y} h (P : cend → Prop) (X : gmap cend Y) : (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) →
    (∀ o, o ∈ dom X → P o) → kinj h X.
  Proof. intros Hi HP o1 o2 v1 v2 E1 E2. apply Hi; apply HP; by eapply elem_of_dom_2. Qed.

  Lemma kinjX_of_inj h (P : cend → Prop) (X : held) A : (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) →
    (∀ o, o ∈ dom X → P o) → (∀ o, o ∈ A → P o) → kinjX h X A.
  Proof. intros Hi HP HA o x Ho Hx. apply Hi; [by apply HP|by apply HA]. Qed.

  Lemma hlow_grenX h i X Ξ Ξ' : kinj h Ξ → kinjX h Ξ X → hlow i X Ξ Ξ' → hlow i (set_map h X) (gren h Ξ) (gren h Ξ').
  Proof.
    intros Hk HX (Hd & Hkp & Hdec).
    assert (kinj h Ξ') as Hk' by (apply (kinj_dom h Ξ); [by rewrite Hd|done]).
    split_and!.
    - rewrite !gren_dom by done. by rewrite Hd.
    - intros k he Hl Hc. destruct (gren_lookup_inv _ _ _ _ Hl) as (o & -> & Ho).
      apply gren_lookup; [done|]. apply (Hkp o he Ho). destruct Hc as [Hc|Hc]; [by left|right].
      apply (kinjX_set_map h Ξ X o HX); [by eapply elem_of_dom_2|done].
    - intros k en Hl HkX HkM. destruct (gren_lookup_inv _ _ _ _ Hl) as (o & -> & Ho).
      assert (o ∉ X) as HoX by (intros HoX; apply HkX; by apply elem_of_map_2).
      destruct (Hdec o en Ho HoX ltac:(set_solver)) as [H1 H2]. split.
      + intros Hid. apply gren_lookup; [done|]. by apply H1.
      + intros Hid. destruct (H2 Hid) as (a' & E' & Ha). exists a'. split; [|done]. by apply gren_lookup.
  Qed.

  Lemma hmove_grenX h i j A Ξ Ξ' : kinj h Ξ → kinjX h Ξ A → hmove i j A Ξ Ξ' →
    hmove i j (set_map h A) (gren h Ξ) (gren h Ξ').
  Proof.
    intros Hk HA (Hd & Hkp & Hmv).
    assert (kinj h Ξ') as Hk' by (apply (kinj_dom h Ξ); [by rewrite Hd|done]).
    split_and!.
    - rewrite !gren_dom by done. by rewrite Hd.
    - intros k he Hl Hc. destruct (gren_lookup_inv _ _ _ _ Hl) as (o & -> & Ho).
      apply gren_lookup; [done|]. apply (Hkp o he Ho). intros HoA. apply Hc. by apply elem_of_map_2.
    - intros k en Hc Hl. destruct (gren_lookup_inv _ _ _ _ Hl) as (o & -> & Ho).
      assert (o ∈ A) as HoA by (apply (kinjX_set_map h Ξ A o HA); [by eapply elem_of_dom_2|done]).
      destruct (Hmv o en HoA Ho) as (a' & E' & Ha). exists a'. split; [|done]. by apply gren_lookup.
  Qed.

  Lemma gren_filter_key h Ξ (P P' : cend * hentry → Prop) `{∀ x, Decision (P x)} `{∀ x, Decision (P' x)} :
    kinj h Ξ → (∀ o he, o ∈ dom Ξ → P (o, he) ↔ P' (h o, he)) →
    gren h (filter P Ξ) = filter P' (gren h Ξ).
  Proof.
    intros Hk HP. assert (kinj h (filter P Ξ)) as Hk' by (apply (kinj_dom h Ξ); [apply dom_filter_subseteq|done]).
    apply map_eq. intros k. apply option_eq. intros he.
    rewrite (gren_lookup_iff h _ k he Hk'), map_lookup_filter_Some, (gren_lookup_iff h _ k he Hk). split.
    - intros (o & -> & Ho). apply map_lookup_filter_Some in Ho as [Ho Hp]. split; [eauto|].
      exact (proj1 (HP o he (elem_of_dom_2 _ _ _ Ho)) Hp).
    - intros [(o & -> & Ho) Hp]. exists o. split; [done|]. apply map_lookup_filter_Some. split; [done|].
      exact (proj2 (HP o he (elem_of_dom_2 _ _ _ Ho)) Hp).
  Qed.

  Lemma gren_filter_notinX h Ξ (A : gset cend) : kinj h Ξ → kinjX h Ξ A →
    gren h (filter (λ oe : cend * hentry, oe.1 ∉ A) Ξ) = filter (λ oe : cend * hentry, oe.1 ∉ (set_map h A : gset cend)) (gren h Ξ).
  Proof.
    intros Hk HA. apply gren_filter_key; [done|]. intros o he Ho. simpl. by rewrite (kinjX_set_map h Ξ A o HA Ho).
  Qed.

  Lemma hrel_gren h C C' Y Y' : kinj h Y → dcomm h → kinjC h Y C → (∀ c, c ∈ C → gch h c ∈ C') →
    Relation.hrel C Y Y' → Relation.hrel C' (gren h Y) (gren h Y').
  Proof.
    intros Hk Hd Hc HC (R & HR & ->). exists (set_map (gch h) R). split.
    - intros c (c0 & -> & Hc0)%elem_of_map. apply HC. by apply HR.
    - apply gren_filter_key; [done|]. intros o he Ho. simpl. rewrite (ech_gch h o Hd). split.
      + intros A B. apply elem_of_map in B as (c & Ec & Hc0). apply A.
        rewrite (Hc o c Ho (HR c Hc0)); [done|by rewrite (ech_gch h o Hd)].
      + intros A B. apply A. by apply elem_of_map_2.
  Qed.

  Lemma hrel_mono C C' Y Y' : C ⊆ C' → Relation.hrel C Y Y' → Relation.hrel C' Y Y'.
  Proof. intros HC (R & HR & ->). exists R. split; [set_solver|done]. Qed.

  Lemma hopen_gren h Cp C' (Mw : gset cend) Ξ1 Ξ2 : kinj h Ξ2 → dom Ξ1 ⊆ dom Ξ2 → dcomm h → kinjX h Ξ2 Mw →
    (∀ c, c ∈ Cp → gch h c ∈ C') → hopen Cp Mw Ξ1 Ξ2 → hopen C' (set_map h Mw : gset cend) (gren h Ξ1) (gren h Ξ2).
  Proof.
    intros Hk Hd1 Hd HX HC [H1 H2].
    assert (kinj h Ξ1) as Hk1 by (apply (kinj_dom h Ξ2); [done|done]).
    assert (∀ o, o ∈ dom Ξ2 → ech o ∈ Cp → edual o ∈ Mw → o ∉ Mw →
      ech (h o) ∈ C' ∧ edual (h o) ∈ (set_map h Mw : gset cend) ∧ h o ∉ (set_map h Mw : gset cend)) as Hm.
    { intros o Ho A B Cc. split_and!.
      - rewrite (ech_gch h o Hd). by apply HC.
      - rewrite <-Hd. by apply elem_of_map_2.
      - by rewrite (kinjX_set_map h Ξ2 Mw o HX Ho). }
    split.
    - intros k he E. destruct (gren_lookup_inv _ _ _ _ E) as (o & -> & Eo).
      destruct (H1 o he Eo) as (S & E2 & HS). exists S. split; [by apply gren_lookup|].
      destruct HS as [(A & B & Cc)|HS]; [left|by right]. apply Hm; [|done..]. apply Hd1. by eapply elem_of_dom_2.
    - intros k he' E Hn. destruct (gren_lookup_inv _ _ _ _ E) as (o & -> & Eo).
      assert (Ξ1 !! o = None) as Hn1.
      { destruct (Ξ1 !! o) as [he1|] eqn:F; [|done]. by rewrite (gren_lookup h Ξ1 o he1 Hk1 F) in Hn. }
      destruct (H2 o he' Eo Hn1) as (A & B & Cc).
      destruct (Hm o (elem_of_dom_2 _ _ _ Eo) A B Cc) as (A' & B' & C'').
      split_and!; done.
  Qed.

  Lemma hopen_hforget C K w X1 X2 : C ## K → hopen C w X1 X2 → hopen C w (hforget K X1) (hforget K X2).
  Proof.
    intros HCK [H1 H2]. split.
    - intros o he E. apply hforget_lookup_Some in E as (he0 & E0 & Hc).
      destruct (H1 o he0 E0) as (S & E2 & HS).
      destruct Hc as [[HK ->]|(HK & Hid & ->)].
      + exists S. split; [by rewrite hforget_lookup_ifc|done].
      + assert (S = he0.2.1.1) as ->.
        { destruct HS as [(A & _)|HS]; [exfalso; by apply (HCK (ech o))|done]. }
        exists sres. split; [|by right]. apply hforget_lookup_Some. eexists. split; [exact E2|].
        right. simpl. split_and!; done.
    - intros o he' E Hn. apply hforget_lookup_Some in E as (he0 & E0 & Hc).
      apply hforget_lookup_None in Hn as [Hn|(he1 & E1 & HK & Hid)].
      + destruct (H2 o he0 E0 Hn) as (A & B & Cc).
        destruct Hc as [[HK ->]|(HK & _ & _)]; [by split_and!|exfalso; by apply (HCK (ech o))].
      + destruct (H1 o he1 E1) as (S & E2 & HS). rewrite E0 in E2. injection E2 as ->.
        destruct HS as [(A & _)|HS]; [exfalso; by apply (HCK (ech o))|].
        destruct Hc as [[HK' _]|(_ & Hid' & _)]; [done|]. exfalso. apply Hid'. simpl. by rewrite HS.
  Qed.

  Lemma hopen_mono C C' w X1 X2 : C ⊆ C' → hopen C w X1 X2 → hopen C' w X1 X2.
  Proof.
    intros HC [H1 H2]. split.
    - intros o he E. destruct (H1 o he E) as (S & E2 & HS). exists S. split; [done|].
      destruct HS as [(A & B & Cc)|HS]; [left; split_and!; [set_solver|done|done]|by right].
    - intros o he' E Hn. destruct (H2 o he' E Hn) as (A & B). split; [set_solver|done].
  Qed.

  Lemma hown_inter (A : gset cend) j Ξ : hown (A ∩ dom Ξ) j Ξ = hown A j Ξ.
  Proof.
    apply map_eq. intros k. rewrite !lookup_hown. destruct (Ξ !! k) eqn:E; simpl; [|done]. f_equal.
    apply elem_of_dom_2 in E. repeat case_decide; set_solver.
  Qed.

  (** The payload ends of a renamed send, on the fused held ends. *)
  Lemma payload_q h (Cp Cq D : gset chan) i (Mw : gset cend) (Z : held) : kinj h Z → dcomm h → kinjX h Z Mw →
    (∀ c, c ∈ Cp → gch h c ∈ Cq) → D ⊆ Cq →
    (∀ e, e ∈ Mw → holds Z i e ∨ (e ∉ dom Z ∧ ech e ∈ Cp)) →
    ∀ e, e ∈ (set_map h Mw : gset cend) → holds (hforget D (gren h Z)) i e ∨ (e ∉ dom (hforget D (gren h Z)) ∧ ech e ∈ Cq).
  Proof.
    intros Hk Hd HX HC HD Hw e He. apply elem_of_map in He as (e0 & -> & He0).
    destruct (Hw e0 He0) as [Hh|[Hn Hc]].
    - pose proof (holds_gren h Z i e0 Hk Hh) as Hg.
      destruct (decide (h e0 ∈ dom (hforget D (gren h Z)))) as [Hin|Hin]; [left; by apply holds_hforget_r|right].
      split; [done|]. destruct Hg as [en Eg]. apply not_elem_of_dom, hforget_lookup_None in Hin as [Hn|(he & E & HK & _)].
      + by rewrite Eg in Hn.
      + by apply HD.
    - right. split.
      + intros Hin. apply (dom_hforget D (gren h Z)) in Hin. rewrite gren_dom in Hin by done.
        apply elem_of_map in Hin as (u & Eu & Hu). apply Hn. by rewrite <-(HX u e0 Hu He0 (eq_sym Eu)).
      + rewrite (ech_gch h e0 Hd). by apply HC.
  Qed.

  Lemma holds_payload_dom (Z : held) i e (Cp : gset chan) : (holds Z i e ∨ (e ∉ dom Z ∧ ech e ∈ Cp)) → e ∈ dom Z → holds Z i e.
  Proof. intros [?|[? _]] He; [done|done]. Qed.

  Lemma hghost_empty (Y Y' : held) : hghost ∅ Y Y' → Y' = Y.
  Proof. intros (R & HR & ->). apply map_filter_id. intros o he _. simpl. set_solver. Qed.

  Lemma hghost_refl K (Y : held) : hghost K Y Y.
  Proof. apply hrel_refl. Qed.

  Lemma hghost_mono K K' (Y Y' : held) : K ⊆ K' → hghost K Y Y' → hghost K' Y Y'.
  Proof. apply hrel_mono. Qed.

  (** The ghost step of p, renamed and forgotten on D: the ghost step of q. *)
  Lemma hghost_fuse K Kq D h (Y Y' : held) (P : cend → Prop) :
    (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Y ∨ ech o ∈ K → P o) → dcomm h →
    (∀ o c, P o → c ∈ K → ech (h o) = gch h c → ech o = c) →
    (∀ c, c ∈ K → gch h c ∈ Kq) → D ## set_map (gch h) K →
    hghost K Y Y' → hghost Kq (hforget D (gren h Y)) (hforget D (gren h Y')).
  Proof.
    intros Hi HP Hd Hch HK HDK Hr.
    assert (kinj h Y) as Ka by (apply (kinj_of_inj h P); [done|intros o Ho; apply HP; by left]).
    apply hforget_hrel. apply (hrel_gren h K); [done|done| |done|done].
    intros o c Ho Hc E. apply (Hch o c); [apply HP; by left|done|done].
  Qed.

  Lemma hshD_hghost h D K (Ξ Y Y' : held) : (∀ o, ech o ∈ K → ech (h o) ∉ D) → hshD h D Ξ Y →
    hghost K Y Y' → hshD h D Ξ Y'.
  Proof.
    intros _ H (R & HR & ->). eapply hshD_trans; [exact H|apply hshD_sub, map_filter_subseteq].
  Qed.

  Lemma hghost_dom K (Y Y' : held) o : hghost K Y Y' → o ∈ dom Y' → o ∈ dom Y ∨ ech o ∈ K.
  Proof. intros (R & HR & ->) Ho. left. by apply dom_filter_subseteq in Ho. Qed.

  (** The renamed events of p on the fused held ends. *)
  Lemma hnext_fclose Cp Cq D h i j b Ξ Ξ' (P : cend → Prop) :
    (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Ξ ∨ ech o ∈ Cp → P o) → dcomm h →
    (∀ o c, P o → c ∈ Cp → ech (h o) = gch h c → ech o = c) →
    (∀ c, c ∈ Cp → gch h c ∈ Cq) → D ## set_map (gch h) Cp → ech (h b) ∉ D →
    hnext Cp (EvSync i j (SClose b)) Ξ Ξ' →
    hnext Cq (EvSync i j (SClose (h b))) (hforget D (gren h Ξ)) (hforget D (gren h Ξ')).
  Proof.
    intros Hi HP Hd Hch HC HDC HbD (Ξ0 & (Ξa & Ξb & H1 & H2 & Ha & Hb & ->) & Hg).
    assert (kinj h Ξ) as Hk by (apply (kinj_of_inj h P); [done|intros o Ho; apply HP; by left]).
    pose proof (hlow_dom _ _ _ _ Ha) as Da. pose proof (hlow_dom _ _ _ _ Hb) as Db. rewrite Da in Db.
    assert (kinj h Ξa) as Ka by (apply (kinj_dom h Ξ); [by rewrite Da|done]).
    assert (kinj h Ξb) as Kb by (apply (kinj_dom h Ξ); [by rewrite Db|done]).
    pose proof (holds_dom _ _ _ H1) as B1. pose proof (holds_dom _ _ _ H2) as B2.
    exists (hforget D (gren h (delete b (delete (edual b) Ξb)))). split; last first.
    { cbn [cghost cpost] in Hg |- *. apply (hghost_fuse (Cp ∖ {[ech b]}) _ D h _ Ξ' P); [done| |done| | | |exact Hg].
      - intros o [Ho|Ho]; apply HP; [left|right; set_solver]. rewrite !dom_delete_L, Db in Ho. set_solver.
      - intros o c Ho Hc E. apply (Hch o c); [done|set_solver|done].
      - intros c Hc. apply elem_of_difference in Hc as [Hc Nc]. apply elem_of_difference. split; [by apply HC|].
        rewrite elem_of_singleton. intros E. apply Nc. apply elem_of_singleton. symmetry.
        apply (Hch b c); [apply HP; by left|done|by rewrite E].
      - intros c HcD Hc. apply elem_of_map in Hc as (c0 & -> & Hc0). apply (HDC _ HcD). apply elem_of_map_2. set_solver. }
    exists (hforget D (gren h Ξa)), (hforget D (gren h Ξb)). split_and!.
    - destruct H1 as [en E]. exists en. rewrite hforget_lookup_ifc by done. by apply gren_lookup.
    - destruct H2 as [en E]. exists en. rewrite hforget_lookup_ifc by (by rewrite ech_edual). rewrite <-Hd. by apply gren_lookup.
    - apply hlow_hforget. replace ({[h b]} : gset cend) with (set_map h ({[b]} : gset cend) : gset cend) by set_solver.
      apply hlow_grenX; [done|apply kinjX_sub; [done|set_solver]|done].
    - apply hlow_hforget.
      replace ({[edual (h b)]} : gset cend) with (set_map h ({[edual b]} : gset cend) : gset cend) by (rewrite set_map_singleton_L, Hd; done).
      apply hlow_grenX; [done|apply kinjX_sub; [done|rewrite Da; set_solver]|done].
    - assert (kinj h (delete (edual b) Ξb)) as K3 by (apply (kinj_dom h Ξ); [rewrite dom_delete_L, Db; set_solver|done]).
      assert (b ∈ dom (delete (edual b) Ξb)) as B3.
      { rewrite dom_delete_L, Db. apply elem_of_difference. split; [done|]. rewrite elem_of_singleton.
        intros E. by apply (edual_ne b). }
      rewrite (gren_delete h _ b K3 B3), (gren_delete h Ξb (edual b) Kb) by (by rewrite Db).
      by rewrite !hforget_delete, Hd.
  Qed.

  Lemma hnext_fsel Cp Cq D h i j b k Ξ Ξ' (P : cend → Prop) :
    (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Ξ ∨ ech o ∈ Cp → P o) → dcomm h →
    (∀ o c, P o → c ∈ Cp → ech (h o) = gch h c → ech o = c) →
    (∀ c, c ∈ Cp → gch h c ∈ Cq) → D ## set_map (gch h) Cp → ech (h b) ∉ D →
    hnext Cp (EvSync i j (SSel b k)) Ξ Ξ' →
    hnext Cq (EvSync i j (SSel (h b) k)) (hforget D (gren h Ξ)) (hforget D (gren h Ξ')).
  Proof.
    intros Hi HP Hd Hch HC HDC HbD (Ξ0 & (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & E1 & E2 & Ha & Hb & ->) & Hg).
    assert (kinj h Ξ) as Hk by (apply (kinj_of_inj h P); [done|intros o Ho; apply HP; by left]).
    assert (b ∈ dom Ξ) as Hbd by (by eapply elem_of_dom_2).
    assert (edual b ∈ dom Ξ) as Hbd' by (by eapply elem_of_dom_2).
    pose proof (hlow_dom _ _ _ _ Ha) as Da. pose proof (hlow_dom _ _ _ _ Hb) as Db. rewrite Da in Db.
    assert (kinj h Ξa) as Ka by (apply (kinj_dom h Ξ); [by rewrite Da|done]).
    assert (kinj h Ξb) as Kb by (apply (kinj_dom h Ξ); [by rewrite Db|done]).
    set (Y := <[b := (i, ((sres, sel_pt x k), (m.1, m)))]> (<[edual b := (j, ((sres, bra_pt x' k), (m'.1, m')))]> Ξb)).
    assert (dom Y = dom Ξ) as DY by (unfold Y; rewrite !dom_insert_L, Db; set_solver).
    assert (gren h Y = <[h b := (i, ((sres, sel_pt x k), (m.1, m)))]> (<[edual (h b) := (j, ((sres, bra_pt x' k), (m'.1, m')))]> (gren h Ξb))) as EY.
    { unfold Y. rewrite !gren_insert; [by rewrite Hd| |].
      + apply (kinj_dom h Ξ); [rewrite dom_insert_L, Db; set_solver|done].
      + apply (kinj_dom h Ξ); [rewrite !dom_insert_L, Db; set_solver|done]. }
    exists (hforget D (gren h Y)). split; last first.
    { apply (hghost_fuse Cp Cq D h Y Ξ' P); [done| |done|done|done|done|exact Hg].
      intros o [Ho|Ho]; apply HP; [left; by rewrite <-DY|by right]. }
    exists S0, x, a, m, S0', x', a', m', (hforget D (gren h Ξa)), (hforget D (gren h Ξb)). split_and!.
    - rewrite hforget_lookup_ifc by done. by apply gren_lookup.
    - rewrite hforget_lookup_ifc by (by rewrite ech_edual). rewrite <-Hd. by apply gren_lookup.
    - apply hlow_hforget. replace ({[h b]} : gset cend) with (set_map h ({[b]} : gset cend) : gset cend) by set_solver.
      apply hlow_grenX; [done|apply kinjX_sub; [done|set_solver]|done].
    - apply hlow_hforget.
      replace ({[edual (h b)]} : gset cend) with (set_map h ({[edual b]} : gset cend) : gset cend) by (rewrite set_map_singleton_L, Hd; done).
      apply hlow_grenX; [done|apply kinjX_sub; [done|rewrite Da; set_solver]|done].
    - by rewrite <-hforget_insert_sres, <-hforget_insert_sres, <-EY.
  Qed.

  Lemma hnext_fforce Cp Cq D h i Ξ Ξ' (P : cend → Prop) :
    (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Ξ ∨ ech o ∈ Cp → P o) → dcomm h →
    (∀ o c, P o → c ∈ Cp → ech (h o) = gch h c → ech o = c) →
    (∀ c, c ∈ Cp → gch h c ∈ Cq) → D ## set_map (gch h) Cp →
    hnext Cp (EvSolo i LForce PickNone) Ξ Ξ' →
    hnext Cq (EvSolo i LForce PickNone) (hforget D (gren h Ξ)) (hforget D (gren h Ξ')).
  Proof.
    intros Hi HP Hd Hch HC HDC (Ξ0 & H & Hg). simpl in H.
    assert (kinj h Ξ) as Hk by (apply (kinj_of_inj h P); [done|intros o Ho; apply HP; by left]).
    exists (hforget D (gren h Ξ0)). split.
    - simpl. apply hlow_hforget.
      replace (∅ : gset cend) with (set_map h (∅ : gset cend) : gset cend) by set_solver.
      apply hlow_grenX; [done|apply kinjX_sub; [done|set_solver]|done].
    - apply (hghost_fuse Cp Cq D h Ξ0 Ξ' P); [done| |done|done|done|done|exact Hg].
      intros o [Ho|Ho]; apply HP; [left; by rewrite <-(hlow_dom _ _ _ _ H)|by right].
  Qed.

  Lemma hnext_fspawn Cp Cq D h i v v' j Ξ Ξ' (P : cend → Prop) :
    (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Ξ ∨ ech o ∈ Cp → P o) → dcomm h →
    (∀ o c, P o → c ∈ Cp → ech (h o) = gch h c → ech o = c) →
    (∀ c, c ∈ Cp → gch h c ∈ Cq) → D ## set_map (gch h) Cp →
    hnext Cp (EvSolo i (LSpawn v) (PickChild j)) Ξ Ξ' →
    hnext Cq (EvSolo i (LSpawn v') (PickChild j)) (hforget D (gren h Ξ)) (hforget D (gren h Ξ')).
  Proof.
    intros Hi HP Hd Hch HC HDC (Ξ0 & (A & HA & ->) & Hg).
    assert (kinj h Ξ) as Hk by (apply (kinj_of_inj h P); [done|intros o Ho; apply HP; by left]).
    exists (hforget D (gren h (hown A j Ξ))). split.
    - exists (set_map h A ∩ dom (hforget D (gren h Ξ))). split.
      + intros e [He Hed]%elem_of_intersection. apply elem_of_map in He as (e0 & -> & He0).
        apply holds_hforget_r; [|done]. by apply holds_gren, HA.
      + rewrite hown_inter, <-hforget_hown. f_equal. apply hown_gren; [done|]. intros e He. by eapply holds_dom, HA.
    - apply (hghost_fuse Cp Cq D h _ Ξ' P); [done| |done|done|done|done|exact Hg].
      intros o [Ho|Ho]; apply HP; [left; by rewrite <-(dom_hown A j Ξ)|by right].
  Qed.

  (** Offers. *)
  Lemma hghost_fuse_off (Cp Cq D : gset chan) h (Y Y' : held) (P : cend → Prop) :
    (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Y ∨ ech o ∈ Cp → P o) → dcomm h →
    (∀ o c, P o → c ∈ Cp → ech (h o) = gch h c → ech o = c) →
    (∀ c, c ∈ Cp → gch h c ∈ Cq) → D ## set_map (gch h) Cp →
    hghost ∅ Y Y' → hghost ∅ (hforget D (gren h Y)) (hforget D (gren h Y')).
  Proof. intros Hi HP Hd Hch HC HDC Hg. rewrite (hghost_empty _ _ Hg). apply hghost_refl. Qed.

  Lemma hnext_foclose Cp Cq D h i b Ξ Ξ' (P : cend → Prop) :
    (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Ξ ∨ ech o ∈ Cp → P o) → dcomm h →
    (∀ o c, P o → c ∈ Cp → ech (h o) = gch h c → ech o = c) →
    (∀ c, c ∈ Cp → gch h c ∈ Cq) → D ## set_map (gch h) Cp → ech (h b) ∉ D →
    hnext Cp (EvOffer i (SClose b)) Ξ Ξ' →
    hnext Cq (EvOffer i (SClose (h b))) (hforget D (gren h Ξ)) (hforget D (gren h Ξ')).
  Proof.
    intros Hi HP Hd Hch HC HDC HbD (Ξ0 & Hs0 & Hg).
    exists (hforget D (gren h Ξ0)). split; last first.
    { apply (hghost_fuse_off Cp Cq D h Ξ0 Ξ' P); [done| |done|done|done|done|exact Hg].
      destruct Hs0 as (Ξ1 & H1 & Hl & ->).
      intros o [Ho|Ho]; apply HP; [left|by right]. rewrite dom_delete_L, (hlow_dom _ _ _ _ Hl) in Ho. set_solver. }
    assert (kinj h Ξ) as Hk by (apply (kinj_of_inj h P); [done|intros o Ho; apply HP; by left]).
    clear Hg. revert Hs0. intros (Ξ1 & H1 & Hl & ->).
    pose proof (hlow_dom _ _ _ _ Hl) as D1.
    assert (kinj h Ξ1) as K1 by (apply (kinj_dom h Ξ); [by rewrite D1|done]).
    exists (hforget D (gren h Ξ1)). split_and!.
    - destruct H1 as [en E]. exists en. rewrite hforget_lookup_ifc by done. by apply gren_lookup.
    - apply hlow_hforget. replace ({[h b]} : gset cend) with (set_map h ({[b]} : gset cend) : gset cend) by set_solver.
      apply hlow_grenX; [done|apply kinjX_sub; [done|apply holds_dom in H1; set_solver]|done].
    - rewrite gren_delete; [by rewrite hforget_delete|done|]. rewrite D1. by eapply holds_dom.
  Qed.

  Lemma hnext_fosel Cp Cq D h i b k Ξ Ξ' (P : cend → Prop) :
    (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Ξ ∨ ech o ∈ Cp → P o) → dcomm h →
    (∀ o c, P o → c ∈ Cp → ech (h o) = gch h c → ech o = c) →
    (∀ c, c ∈ Cp → gch h c ∈ Cq) → D ## set_map (gch h) Cp → ech (h b) ∉ D →
    hnext Cp (EvOffer i (SSel b k)) Ξ Ξ' →
    hnext Cq (EvOffer i (SSel (h b) k)) (hforget D (gren h Ξ)) (hforget D (gren h Ξ')).
  Proof.
    intros Hi HP Hd Hch HC HDC HbD (Ξ0 & Hs0 & Hg).
    exists (hforget D (gren h Ξ0)). split; last first.
    { apply (hghost_fuse_off Cp Cq D h Ξ0 Ξ' P); [done| |done|done|done|done|exact Hg].
      destruct Hs0 as (S0 & x & a & m & S1 & S2 & Ξ1 & E1 & U1 & Hl & ->).
      intros o [Ho|Ho]; apply HP; [left|by right]. rewrite dom_insert_L, (hlow_dom _ _ _ _ Hl) in Ho. apply elem_of_dom_2 in E1. set_solver. }
    assert (kinj h Ξ) as Hk by (apply (kinj_of_inj h P); [done|intros o Ho; apply HP; by left]).
    clear Hg. revert Hs0. intros (S0 & x & a & m & S1 & S2 & Ξ1 & E1 & U1 & Hl & ->).
    pose proof (hlow_dom _ _ _ _ Hl) as D1.
    assert (kinj h Ξ1) as K1 by (apply (kinj_dom h Ξ); [by rewrite D1|done]).
    exists S0, x, a, m, S1, S2, (hforget D (gren h Ξ1)). split_and!.
    - rewrite hforget_lookup_ifc by done. by apply gren_lookup.
    - done.
    - apply hlow_hforget. replace ({[h b]} : gset cend) with (set_map h ({[b]} : gset cend) : gset cend) by set_solver.
      apply hlow_grenX; [done|apply kinjX_sub; [done|apply elem_of_dom_2 in E1; set_solver]|done].
    - rewrite gren_insert; [by rewrite hforget_insert|].
      apply (kinj_dom h Ξ); [rewrite dom_insert_L, D1; apply elem_of_dom_2 in E1; set_solver|done].
  Qed.

  Lemma hnext_fobra Cp Cq D h i b k Ξ Ξ' (P : cend → Prop) :
    (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Ξ ∨ ech o ∈ Cp → P o) → dcomm h →
    (∀ o c, P o → c ∈ Cp → ech (h o) = gch h c → ech o = c) →
    (∀ c, c ∈ Cp → gch h c ∈ Cq) → D ## set_map (gch h) Cp → ech (h b) ∉ D →
    hnext Cp (EvOffer i (SBra b k)) Ξ Ξ' →
    hnext Cq (EvOffer i (SBra (h b) k)) (hforget D (gren h Ξ)) (hforget D (gren h Ξ')).
  Proof.
    intros Hi HP Hd Hch HC HDC HbD (Ξ0 & Hs0 & Hg).
    exists (hforget D (gren h Ξ0)). split; last first.
    { apply (hghost_fuse_off Cp Cq D h Ξ0 Ξ' P); [done| |done|done|done|done|exact Hg].
      destruct Hs0 as (S0 & x & a & m & S1 & S2 & Ξ1 & E1 & U1 & Hl & ->).
      intros o [Ho|Ho]; apply HP; [left|by right]. rewrite dom_insert_L, (hlow_dom _ _ _ _ Hl) in Ho. apply elem_of_dom_2 in E1. set_solver. }
    assert (kinj h Ξ) as Hk by (apply (kinj_of_inj h P); [done|intros o Ho; apply HP; by left]).
    clear Hg. revert Hs0. intros (S0 & x & a & m & S1 & S2 & Ξ1 & E1 & U1 & Hl & ->).
    pose proof (hlow_dom _ _ _ _ Hl) as D1.
    assert (kinj h Ξ1) as K1 by (apply (kinj_dom h Ξ); [by rewrite D1|done]).
    exists S0, x, a, m, S1, S2, (hforget D (gren h Ξ1)). split_and!.
    - rewrite hforget_lookup_ifc by done. by apply gren_lookup.
    - done.
    - apply hlow_hforget. replace ({[h b]} : gset cend) with (set_map h ({[b]} : gset cend) : gset cend) by set_solver.
      apply hlow_grenX; [done|apply kinjX_sub; [done|apply elem_of_dom_2 in E1; set_solver]|done].
    - rewrite gren_insert; [by rewrite hforget_insert|].
      apply (kinj_dom h Ξ); [rewrite dom_insert_L, D1; apply elem_of_dom_2 in E1; set_solver|done].
  Qed.

  (** Discards. *)
  Lemma gren_delete_any {Y} h (m : gmap cend Y) o : kinj h m → (∀ o', o' ∈ dom m → h o' = h o → o' = o) →
    gren h (delete o m) = delete (h o) (gren h m).
  Proof.
    intros Hk Ho. destruct (decide (o ∈ dom m)) as [Hin|Hn]; [by apply gren_delete|].
    assert (m !! o = None) as Eo by (by apply not_elem_of_dom).
    assert (gren h m !! h o = None) as Eho.
    { apply not_elem_of_dom. rewrite gren_dom by done. intros (o' & E & Ho')%elem_of_map.
      apply Hn. by rewrite <-(Ho o' Ho' (eq_sym E)). }
    rewrite (delete_id m o Eo). by rewrite (delete_id (gren h m) (h o) Eho).
  Qed.

  Lemma hforget_keep_out K (Y : held) : (∀ k, k ∈ dom Y → ech k ∉ K) → hforget K Y = Y.
  Proof.
    intros H. apply map_eq. intros k. rewrite lookup_hforget. destruct (Y !! k) as [he|] eqn:E; simpl; [|done].
    rewrite decide_False; [done|]. apply H. by eapply elem_of_dom_2.
  Qed.

  (** A discard of p, renamed, off the fused pairs. *)
  Lemma hnext_fdiscard Cp Cq D h i b Ξ Ξ' (P : cend → Prop) :
    (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Ξ ∨ ech o ∈ Cp → P o) → dcomm h →
    (∀ o c, P o → c ∈ Cp → ech (h o) = gch h c → ech o = c) →
    (∀ c, c ∈ Cp → gch h c ∈ Cq) → D ## set_map (gch h) Cp → ech (h b) ∉ D → P b →
    (ech (h b) ∈ Cq ↔ ech b ∈ Cp) →
    hnext Cp (EvSolo i (LDiscard b) PickNone) Ξ Ξ' →
    hnext Cq (EvSolo i (LDiscard (h b)) PickNone) (hforget D (gren h Ξ)) (hforget D (gren h Ξ')).
  Proof.
    intros Hi HP Hd Hch HC HDC HbD Pb Hbq (Ξ0 & Hs0 & Hg).
    destruct Hs0 as (Ξo & Do & Eo & Io & E0).
    assert (∃ X, Ξ0 = Ξo ∪ delete b X ∧ (ech b ∈ Cp ∧ X = delete (edual b) Ξ ∨ ech b ∉ Cp ∧ X = Ξ)) as (X & E0' & HX).
    { assert (ech b ∈ Cp ∨ ech b ∉ Cp) as [Hb|Nb] by (destruct (decide (ech b ∈ Cp)); [by left|by right]).
      - exists (delete (edual b) Ξ). rewrite (decide_True _ _ Hb) in E0. split; [done|by left].
      - exists Ξ. rewrite (decide_False _ _ Nb) in E0. split; [done|by right]. }
    clear E0.
    assert (kinj h Ξ) as Hk by (apply (kinj_of_inj h P); [done|intros o Ho; apply HP; by left]).
    assert (dom X ⊆ dom Ξ) as DX by (destruct HX as [[_ ->]|[_ ->]]; [rewrite dom_delete_L; set_solver|done]).
    assert (∀ o, o ∈ dom Ξo → o = edual b ∧ ech b ∈ Cp) as HDo.
    { intros o Ho. split; [set_solver|].
      assert (ech b ∈ Cp ∨ ech b ∉ Cp) as [Hb|Nb] by (destruct (decide (ech b ∈ Cp)); [by left|by right]); [done|].
      rewrite (Eo Nb), dom_empty_L in Ho. set_solver. }
    assert (Ξo ##ₘ delete b X) as Hdj.
    { apply map_disjoint_dom. intros o H1 H2. destruct (HDo o H1) as [-> Hb].
      destruct HX as [[_ ->]|[Nb _]]; [rewrite !dom_delete_L in H2; set_solver|by apply Nb]. }
    assert (∀ o, o ∈ dom Ξ0 ∨ ech o ∈ Cp → P o) as HP0.
    { intros o [Ho|Ho]; [|apply HP; by right]. rewrite E0', dom_union_L, dom_delete_L in Ho.
      apply elem_of_union in Ho as [Ho|Ho].
      - destruct (HDo o Ho) as [-> Hb]. apply HP. right. by rewrite ech_edual.
      - apply HP. left. apply DX. set_solver. }
    exists (hforget D (gren h Ξ0)). split; last first.
    { cbn [cghost cpost] in Hg |- *. apply (hghost_fuse (Cp ∖ {[ech b]}) _ D h _ Ξ' P); [done| |done| | | |exact Hg].
      - intros o [Ho|Ho]; apply HP0; [by left|right; set_solver].
      - intros o c Ho Hc E. apply (Hch o c); [done|set_solver|done].
      - intros c Hc. apply elem_of_difference in Hc as [Hc Nc]. apply elem_of_difference. split; [by apply HC|].
        rewrite elem_of_singleton. intros E. apply Nc. apply elem_of_singleton. symmetry.
        apply (Hch b c); [done|done|by rewrite E].
      - intros c HcD Hc. apply elem_of_map in Hc as (c0 & -> & Hc0). apply (HDC _ HcD). apply elem_of_map_2. set_solver. }
    exists (gren h Ξo). split_and!.
    - intros k Hk'. apply elem_of_dom in Hk' as [he G]. destruct (gren_lookup_inv _ _ _ _ G) as (o & -> & Go).
      destruct (HDo o (elem_of_dom_2 _ _ _ Go)) as [-> _]. rewrite Hd. set_solver.
    - intros Nb. rewrite (Eo (λ Hb, Nb (proj2 Hbq Hb))). apply gren_empty.
    - intros k he G. destruct (gren_lookup_inv _ _ _ _ G) as (o & -> & Go). exact (Io o he Go).
    - rewrite E0'. assert (kinj h (Ξo ∪ delete b X)) as KU.
      { apply (kinj_of_inj h P); [done|]. intros o Ho. apply HP0. left. by rewrite E0'. }
      rewrite gren_union by done. rewrite hforget_union_disj by (by apply gren_disjoint).
      rewrite (hforget_keep_out D (gren h Ξo)).
      2:{ intros k Hk'. apply elem_of_dom in Hk' as [he G]. destruct (gren_lookup_inv _ _ _ _ G) as (o & -> & Go).
          destruct (HDo o (elem_of_dom_2 _ _ _ Go)) as [-> _]. by rewrite Hd, ech_edual. }
      f_equal. assert (kinj h X) as KX by (apply (kinj_mono h Ξ); [exact DX|exact Hk]).
      rewrite gren_delete_any; [|done|].
      2:{ intros o' Ho' E. apply Hi; [apply HP; left; by apply DX|done|done]. }
      rewrite hforget_delete. f_equal. destruct HX as [[Hb ->]|[Nb ->]].
      + rewrite (decide_True _ _ (proj2 Hbq Hb)). rewrite gren_delete_any; [|done|].
        * by rewrite hforget_delete, Hd.
        * intros o' Ho' E. apply Hi; [apply HP; by left|apply HP; right; by rewrite ech_edual|done].
      + by rewrite (decide_False _ _ (λ H, Nb (proj1 Hbq H))).
  Qed.

  (** A discard of one end of a fused pair releases its channel. *)
  Lemma hforget_release_q K (G : held) y : ech y ∈ K →
    hforget (K ∖ {[ech y]}) (delete y G) =
      filter (λ kv : cend * hentry, kv.1 = edual y) G ∪ delete y (delete (edual y) (hforget K G)).
  Proof.
    intros HK. apply map_eq. intros k.
    assert (y ≠ edual y) as Ne by (apply not_eq_sym, edual_ne).
    destruct (decide (k = y)) as [->|Nk1]; [|destruct (decide (k = edual y)) as [->|Nk2]].
    - rewrite lookup_union_r; [|apply map_lookup_filter_None; right; intros x _ E; simpl in E; by apply Ne].
      rewrite lookup_delete_eq. apply hforget_lookup_None. left. apply lookup_delete_eq.
    - rewrite hforget_lookup_ifc by (rewrite ech_edual; set_solver). rewrite lookup_delete_ne by done.
      destruct (G !! edual y) as [he|] eqn:Eb.
      + symmetry. apply lookup_union_Some_l. by apply map_lookup_filter_Some.
      + rewrite lookup_union_r; [|apply map_lookup_filter_None; by left].
        rewrite lookup_delete_ne by done. by rewrite lookup_delete_eq.
    - rewrite lookup_union_r.
      2:{ apply map_lookup_filter_None. right. intros x _ E. simpl in E. by apply Nk2. }
      rewrite hforget_delete, !lookup_delete_ne by congruence.
      apply hforget_lookup_ext.
      assert (ech k ≠ ech y) as Nk.
      { intros E. destruct (ech_eq _ _ E) as [E'|E']; [congruence|]. apply Nk2. rewrite E'. by rewrite edual_edual. }
      set_solver.
  Qed.

  Lemma hnext_gren_olink C h i b1 b2 Ξ Ξ' : kinj h Ξ →
    hnext C (EvOffer i (SLink ({[b1]} ∪ {[b2]}))) Ξ Ξ' →
    ∃ o1 o2, ({[b1]} ∪ {[b2]} : gset cend) = {[o1]} ∪ {[o2]} ∧ o1 ≠ o2 ∧ hlinkok i o1 o2 Ξ ∧
      hlinkok i (h o1) (h o2) (gren h Ξ) ∧ gren h (delete o1 (delete o2 Ξ)) = delete (h o1) (delete (h o2) (gren h Ξ)) ∧
      hghost ∅ (delete o1 (delete o2 Ξ)) Ξ'.
  Proof.
    intros Hk (Ξ0 & (o1 & o2 & E & Hne & Hl & ->) & Hg). exists o1, o2. split_and!; [done|done|done|by apply hlinkok_gren| |exact Hg].
    destruct (hlinkok_dom _ _ _ _ Hl) as [D1 D2].
    rewrite gren_delete, gren_delete; [done|done|done| |].
    - apply (kinj_dom h Ξ); [rewrite dom_delete_L; set_solver|done].
    - rewrite dom_delete_L. set_solver.
  Qed.

  Lemma hopen_out C w (X1 X2 : held) o : hopen C w X1 X2 → ech o ∉ C → X2 !! o = X1 !! o.
  Proof.
    intros [H1 H2] Ho. destruct (X1 !! o) as [he|] eqn:E1.
    - destruct (H1 o he E1) as (S & E2 & [(A & _)| ->]); [done|]. rewrite E2. by destruct he as [? [[? ?] ?]].
    - destruct (X2 !! o) as [he'|] eqn:E2; [|done]. by destruct (H2 o he' E2 E1) as (A & _).
  Qed.

  Lemma hlow_idle_back i X (Ξ Ξ1 : held) u he1 : hlow i X Ξ Ξ1 → Ξ1 !! u = Some he1 → idle he1.2.1.1 → Ξ !! u = Some he1.
  Proof.
    intros (Hd & Hk & Hdec) E1 Hi.
    assert (u ∈ dom Ξ) as [hx Ex]%elem_of_dom by (rewrite <-Hd; by eapply elem_of_dom_2).
    destruct (decide (hx.1 ≠ i ∨ u ∈ X)) as [Hc|Hc]; [rewrite (Hk u hx Ex Hc) in E1; by injection E1 as ->|].
    destruct hx as [t en]. simpl in Hc.
    assert (t = i ∧ u ∉ X) as [-> HX] by (split; [destruct (decide (t = i)); [done|tauto]|tauto]).
    destruct (Hdec u en Ex HX (not_elem_of_empty u)) as [A B]. destruct (decide (idle en.1.1)) as [Hi'|Hi'].
    - rewrite (A Hi') in E1. by injection E1 as <-.
    - destruct (B Hi') as (a' & E' & _). rewrite E' in E1. injection E1 as <-. simpl in Hi. by exfalso.
  Qed.

  (** An offered send of p that opens fused channels: those of D ∖ D'. *)
  Lemma hsnd_fuse_open Cp Cq D D' h i b (Mw : gset cend) Ξ Ξ' (P : cend → Prop) :
    (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Ξ ∨ ech o ∈ Cp → P o) →
    dcomm h → (∀ o c, P o → c ∈ Cp → ech (h o) = gch h c → ech o = c) →
    D ## set_map (gch h) Cp → set_map (gch h) Cp ⊆ Cq → D ⊆ Cq →
    ech (h b) ∉ D → D' ⊆ D → (∀ c, c ∈ D → c ∉ D' → c ∈ mchans (set_map h Mw : gset cend)) →
    (∀ o he, Ξ !! o = Some he → fle he.2.2.1 he.2.2.2.1 ∧ is_Some he.2.2.2.1) →
    hsnd Cp Mw i b Ξ Ξ' →
    hsnd Cq (set_map h Mw : gset cend) i (h b) (hforget D (gren h Ξ)) (hforget D' (gren h Ξ')).
  Proof.
    intros Hi HP Hd Hch HDC HCq HDq HbD HD'D HDS Hcap (S0 & x & a & m & ξ & U & S & Ξ1 & Ξ2 & E1 & U1 & Hw & H1 & Hr & E0).
    assert (∀ e, e ∈ Mw → P e) as HPw.
    { intros e He. apply HP. destruct (Hw e He) as [[en Ee]|[_ Hc0]]; [left; by eapply elem_of_dom_2|by right]. }
    pose proof (hlow_dom _ _ _ _ H1) as D1.
    assert (b ∈ dom Ξ) as Hbd by (by eapply elem_of_dom_2).
    assert (dom Ξ1 ⊆ dom Ξ2) as D12.
    { intros o [he E]%elem_of_dom. destruct (proj1 Hr o he E) as (S' & E' & _). by eapply elem_of_dom_2. }
    assert (∀ o, o ∈ dom Ξ2 → o ∈ dom Ξ ∨ ech o ∈ Cp) as HP2.
    { intros o [he' E']%elem_of_dom. destruct (Ξ1 !! o) as [he1|] eqn:F; [left; rewrite <-D1; by eapply elem_of_dom_2|].
      right. by destruct (proj2 Hr o he' E' F) as (A & _). }
    assert (kinj h Ξ) as Hk by (apply (kinj_of_inj h P); [done|intros o Ho; apply HP; by left]).
    assert (kinj h Ξ2) as K2 by (apply (kinj_of_inj h P); [done|intros o Ho; by apply HP, HP2]).
    assert (kinj h Ξ1) as K1 by (apply (kinj_dom h Ξ2); [done|done]).
    assert (kinjX h Ξ2 (Mw)) as X2 by (apply (kinjX_of_inj h P); [done|intros o Ho; by apply HP, HP2|done]).
    assert (kinjX h Ξ (Mw)) as X0 by (apply (kinjX_of_inj h P); [done|intros o Ho; apply HP; by left|done]).
    assert (∀ c, c ∈ Cp → gch h c ∈ Cq) as HC by (intros c Hc; apply HCq; by apply elem_of_map_2).
    subst Ξ'.
    pose proof (hopen_gren h Cp (set_map (gch h) Cp) Mw Ξ1 Ξ2 K2 D12 Hd X2 ltac:(intros c Hc; by apply elem_of_map_2) Hr) as HO.
    assert (∀ o, ech o ∈ D → gren h Ξ2 !! o = gren h Ξ1 !! o) as Hout.
    { intros o Ho. apply (hopen_out (set_map (gch h) Cp) (set_map h Mw : gset cend)); [done|]. intros Hin. by apply (HDC (ech o)). }
    set (G := gren h Ξ2).
    set (Y := filter (λ oe : cend * hentry, ech oe.1 ∈ D ∧ ech oe.1 ∉ D' ∧ oe.1 ∉ (set_map h Mw : gset cend)) G).
    exists S0, x, a, m, ξ, U, S, (hforget D (gren h Ξ1)), (Y ∪ hforget D G). split_and!.
    - rewrite hforget_lookup_ifc by done. by apply gren_lookup.
    - done.
    - intros e He. destruct (payload_q h Cp Cq D i Mw Ξ Hk Hd X0 HC HDq Hw e He) as [?|?]; [by left|by right].
    - apply hlow_hforget.
      replace ({[h b]} ∪ set_map h (Mw) : gset cend) with (set_map h ({[b]} ∪ Mw) : gset cend) by set_solver.
      apply hlow_grenX; [done| |done]. apply kinjX_union; [apply kinjX_sub; [done|set_solver]|done].
    - split.
      + intros o he E. apply hforget_lookup_Some in E as (he0 & E0 & Hc).
        destruct (proj1 HO o he0 E0) as (S' & E2' & HS').
        destruct Hc as [[HK ->]|(HK & Hid & ->)].
        * exists S'. split.
          -- apply lookup_union_Some_raw. right. split.
             ++ apply map_lookup_filter_None. right. intros he' _ [A _]. done.
             ++ by rewrite hforget_lookup_ifc.
          -- destruct HS' as [(A & B & Cc)|HS']; [left; split_and!; [by apply HCq|done|done]|by right].
        * assert (G !! o = Some he0) as EG by (unfold G; by rewrite Hout).
          destruct (decide (ech o ∉ D' ∧ o ∉ (set_map h Mw : gset cend))) as [[ND' Nf]|Hn].
          -- exists he0.2.1.1. split.
             ++ apply lookup_union_Some_raw. left. apply map_lookup_filter_Some. split; [by destruct he0 as [? [[? ?] ?]]|done].
             ++ left. split_and!; [by apply HDq|(destruct (proj1 (ech_mchans _ (set_map h Mw : gset cend)) (HDS _ HK ND')) as [Hm|Hm]; [by destruct Nf|exact Hm])|done].
          -- exists sres. split; [|by right]. apply lookup_union_Some_raw. right. split.
             ++ apply map_lookup_filter_None. right. intros he' _ (A & B & Cc). by apply Hn.
             ++ apply hforget_lookup_Some. eexists. split; [exact EG|]. right. by split_and!.
      + intros o he' E Hn. apply lookup_union_Some_raw in E as [EY|[EYn EF]].
        * apply map_lookup_filter_Some in EY as [EG (HK & ND' & Nf)]. simpl in HK, ND', Nf.
          apply hforget_lookup_None in Hn as [Hn|(he1 & E1' & _ & Hi1)].
          -- unfold G in EG. rewrite Hout in EG by done. by rewrite Hn in EG.
          -- unfold G in EG. rewrite Hout, E1' in EG by done. injection EG as <-.
             destruct (gren_lookup_inv _ _ _ _ E1') as (u & -> & Eu).
             split_and!; [by apply HDq|(destruct (proj1 (ech_mchans _ (set_map h Mw : gset cend)) (HDS _ HK ND')) as [Hm|Hm]; [by destruct Nf|exact Hm])|done].
        * apply hforget_lookup_Some in EF as (he0 & E0 & [[HK ->]|(HK & Hid & ->)]).
          -- rewrite hforget_lookup_ifc in Hn by done.
             destruct (proj2 HO o he0 E0 Hn) as (A & B & Cc). split_and!; [by apply HCq|done..].
          -- exfalso. unfold G in E0. rewrite Hout in E0 by done.
             apply hforget_lookup_None in Hn as [Hn|(he1 & E1' & _ & Hi1)]; [by rewrite Hn in E0|].
             rewrite E1' in E0. injection E0 as ->. by apply Hid.
    - rewrite gren_insert.
      + rewrite hforget_insert by set_solver. f_equal. rewrite gren_filter_notinX by done. fold G.
        rewrite hforget_filter_key; [|intros; simpl; tauto].
        apply map_eq. intros k. rewrite !map_lookup_filter.
        destruct (decide (k ∈ (set_map h (Mw) : gset cend))) as [Hk1|Hk1].
        * destruct (hforget D' G !! k), ((Y ∪ hforget D G) !! k); simpl; rewrite ?option_guard_False; try done; simpl; try (intros HH; by apply HH).
        * destruct (decide (ech k ∈ D ∧ ech k ∉ D')) as [[A B]|A].
          -- assert ((Y ∪ hforget D G) !! k = G !! k) as ->.
             { unfold Y. destruct (G !! k) as [g|] eqn:Gk.
               - apply lookup_union_Some_raw. left. apply map_lookup_filter_Some. split; [done|]. simpl. done.
               - apply lookup_union_None. split; [apply map_lookup_filter_None; by left|].
                 apply hforget_lookup_None. by left. }
            by rewrite hforget_lookup_ifc.
          -- assert (Y !! k = None) as YN.
             { apply map_lookup_filter_None. right. intros g _ (A1 & A2 & _). by apply A. }
             rewrite lookup_union_r by done. f_equal. apply hforget_lookup_ext. split; [intros HK; by apply HD'D|].
             intros HK. destruct (decide (ech k ∈ D')); [done|]. exfalso. by apply A.
      + apply (kinj_of_inj h P); [done|]. intros o Ho. rewrite dom_insert_L in Ho. apply elem_of_union in Ho as [Ho|Ho].
        * apply elem_of_singleton in Ho as ->. apply HP. by left.
        * apply HP, HP2. by apply dom_filter_subseteq in Ho.
  Qed.

  Lemma hshD_hopen h D C w (Ξ1 Ξ2 : held) : (∀ o, ech (h o) ∈ D → ech o ∉ C) → hopen C w Ξ1 Ξ2 → hshD h D Ξ1 Ξ2.
  Proof.
    intros HC Ho o he2 E2 HD. rewrite (hopen_out C w Ξ1 Ξ2 o Ho (HC o HD)) in E2. by exists he2.
  Qed.

  Lemma hrecv_dom K i o Ψin Ξ Ξ' : hrecv K i o Ψin Ξ Ξ' → o ∈ dom Ξ.
  Proof. intros (S0 & x & a & m & ξ & U & S & Ξ1 & E1 & _). by eapply elem_of_dom_2. Qed.

  Lemma hghost_lookup_out K (Y Y' : held) z he : hghost K Y Y' → Y' !! z = Some he → ech z ∉ K → Y !! z = Some he.
  Proof.
    intros (R & HR & ->) E Nz. by apply map_lookup_filter_Some in E as [E _].
  Qed.

  (** The ghost step on restricted channels keeps the interface. *)
  Lemma hifc_hghost C K (Y Y' : held) : K ⊆ C → hghost K Y Y' → hifc C Y' = hifc C Y.
  Proof.
    intros HK (R & HR & ->). apply map_eq. intros o. destruct (decide (ech o ∈ C)) as [Hc|Hc].
    - rewrite !(proj2 (lookup_hifc_None C _ o)); [done|by left|by left].
    - rewrite !lookup_hifc by done. rewrite map_lookup_filter. destruct (Y !! o); simpl; [|done].
      rewrite option_guard_True; [done|]. simpl. intros HR'. apply Hc, HK, HR, HR'.
  Qed.

  (** A pointwise criterion for a ghost step: every entry of Y' is the
      entry of Y, and every entry of Y that Y' drops lies on K with its
      dual end dropped. *)
  Lemma hghost_crit K (Y Y' : held) :
    (∀ o he', Y' !! o = Some he' → Y !! o = Some he') →
    (∀ o he, Y !! o = Some he → Y' !! o = None → ech o ∈ K ∧ Y' !! edual o = None) →
    hghost K Y Y'.
  Proof.
    intros H1 H2. exists (set_map ech (dom Y ∖ dom Y')). split.
    - intros c (o & -> & Ho)%elem_of_map. apply elem_of_difference in Ho as [[he E]%elem_of_dom Ho2].
      apply not_elem_of_dom in Ho2. by destruct (H2 o he E Ho2).
    - apply map_eq. intros o. rewrite map_lookup_filter. destruct (Y' !! o) as [he'|] eqn:E'.
      + rewrite (H1 o he' E'). simpl. rewrite option_guard_True; [done|]. simpl. intros (o0 & Eo & Ho0)%elem_of_map.
        apply elem_of_difference in Ho0 as [[he0 F]%elem_of_dom Ho2]. apply not_elem_of_dom in Ho2.
        apply ech_eq in Eo as [<- | ->]; [by rewrite E' in Ho2|].
        destruct (H2 _ he0 F Ho2) as [_ Hn]. by rewrite edual_edual, E' in Hn.
      + destruct (Y !! o) as [he|] eqn:E; simpl; [|done]. rewrite option_guard_False; [done|].
        simpl. intros Hn. apply Hn. apply elem_of_map. exists o. split; [done|].
        apply elem_of_difference. split; [by eapply elem_of_dom_2|by apply not_elem_of_dom].
  Qed.

  (** A ghost step followed by the release of one more channel of K. *)
  Lemma hghost_release K (Y Y' : held) c : c ∈ K → hghost K Y Y' →
    hghost K Y (filter (λ oe : cend * hentry, ech oe.1 ≠ c) Y').
  Proof.
    intros Hc (R & HR & ->). exists (R ∪ {[c]}). split; [set_solver|].
    rewrite map_filter_filter. apply map_filter_ext. intros o he _. simpl. set_solver.
  Qed.

  (** The synchronised send of q on the renamed held ends, from the
      decrements and the move of p. *)
  Lemma hstep_fsync_send (Cp Cq D : gset chan) h i j b b' w2 (Mw : gset cend) Ξ Ξa Ξb Ξc Ξn S0 x a m S0' x' a' m' (P : cend → Prop) :
    (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Ξ ∨ ech o ∈ Cp → P o) →
    (∀ e, e ∈ Mw → P e) → dcomm h →
    (∀ c, c ∈ Cp → gch h c ∈ Cq) → D ⊆ Cq → h b' = edual (h b) →
    Ξ !! b = Some (i, ((S0, x), (a, m))) → Ξ !! b' = Some (j, ((S0', x'), (a', m'))) →
    (ech (h b) ∈ D → ¬ idle S0 ∧ ¬ idle S0') →
    (∀ e, e ∈ Mw → holds Ξ i e ∨ (e ∉ dom Ξ ∧ ech e ∈ Cp)) →
    hlow i ({[b]} ∪ Mw) Ξ Ξa → hlow j {[b']} Ξa Ξb → hmove i j (Mw) Ξb Ξc → hacqs Cp Mw Ξ Ξn →
    hstep Cq (EvSync i j (SSend (h b) w2)) (hforget D (gren h Ξ))
      (hforget D (gren h (<[b := (i, ((sres, x⁺), (m.1, m)))]> (<[b' := (j, ((sres, x'⁺), (m'.1, m')))]> (Ξc ∪ Ξn))))).
  Proof.
    intros Hi HP HPw Hd HC HDq Ebb E1 E2 Hlv Hw Ha Hb Hc Hn.
    assert (kinj h Ξ) as Hk by (apply (kinj_of_inj h P); [done|intros o Ho; apply HP; by left]).
    assert (kinjX h Ξ (Mw)) as HX by (apply (kinjX_of_inj h P); [done|intros o Ho; apply HP; by left|done]).
    assert (b ∈ dom Ξ) as Hbd by (by eapply elem_of_dom_2).
    assert (b' ∈ dom Ξ) as Hbd' by (by eapply elem_of_dom_2).
    pose proof (hlow_dom _ _ _ _ Ha) as Da. pose proof (hlow_dom _ _ _ _ Hb) as Db.
    pose proof Hc as (Dc & _). rewrite Da in Db. rewrite Db in Dc.
    assert (kinj h Ξa) as Ka by (apply (kinj_dom h Ξ); [by rewrite Da|done]).
    assert (kinj h Ξb) as Kb by (apply (kinj_dom h Ξ); [by rewrite Db|done]).
    assert (kinj h Ξc) as Kc by (apply (kinj_dom h Ξ); [by rewrite Dc|done]).
    assert (∀ e, e ∈ Mw → e ∈ dom Ξ → holds Ξb i e) as Hwb.
    { intros e He Hed. apply (hlow_holds _ _ _ _ _ _ Hb), (hlow_holds _ _ _ _ _ _ Ha).
      by apply (holds_payload_dom _ _ e Cp (Hw e He)). }
    assert (∀ t y S1 a1 m1 o, Ξ !! o = Some (t, ((S1, y), (a1, m1))) → (ech (h o) ∈ D → ¬ idle S1) →
      ∃ S1', hforget D (gren h Ξ) !! h o = Some (t, ((S1', y), (a1, m1)))) as Lq.
    { intros t y S1 a1 m1 o Eo Hl. rewrite lookup_hforget, (gren_lookup h Ξ o _ Hk Eo). simpl.
      destruct (decide (ech (h o) ∈ D)) as [HD|HD]; [rewrite decide_False by (by apply Hl); by eexists|by eexists]. }
    destruct (Lq i x S0 a m b E1) as (S0q & Q1); [intros HD; by apply Hlv|].
    destruct (Lq j x' S0' a' m' b' E2) as (S0q' & Q2); [intros HD; rewrite Ebb, ech_edual in HD; by apply Hlv|].
    rewrite Ebb in Q2.
    exists (set_map h Mw : gset cend), S0q, x, a, m, S0q', x', a', m', (hforget D (gren h Ξa)), (hforget D (gren h Ξb)), (hforget D (gren h Ξc)). split_and!.
    - done.
    - done.
    - apply (payload_q h Cp Cq D i Mw Ξ); done.
    - apply hlow_hforget.
      replace ({[h b]} ∪ set_map h (Mw) : gset cend) with (set_map h ({[b]} ∪ Mw) : gset cend) by set_solver.
      apply hlow_grenX; [done| |done]. apply kinjX_union; [apply kinjX_sub; [done|set_solver]|done].
    - apply hlow_hforget.
      replace ({[edual (h b)]} : gset cend) with (set_map h ({[b']} : gset cend) : gset cend) by (rewrite set_map_singleton_L, Ebb; done).
      apply hlow_grenX; [done| |done]. apply kinjX_sub; [done|rewrite Da; set_solver].
    - apply hmove_hforget.
      { intros e He Hed. apply elem_of_map in He as (e0 & -> & He0).
        rewrite gren_dom in Hed by done. apply elem_of_map in Hed as (u & Eu & Hu). rewrite Db in Hu.
        rewrite (HX u e0 Hu He0 (eq_sym Eu)) in Hu. apply holds_gren; [done|]. by apply Hwb. }
      apply hmove_grenX; [done| |done]. apply (kinjX_dom h Ξ); [by rewrite Db|done].
    - assert (∀ o, o ∈ dom Ξn → P o) as Pn.
      { intros o Ho. apply HP. right. by destruct (Hn o Ho) as [? _]. }
      assert (∀ o, o ∈ dom (Ξc ∪ Ξn) → P o) as Pcn.
      { intros o Ho. rewrite dom_union_L, Dc in Ho. apply elem_of_union in Ho as [Ho|Ho]; [apply HP; by left|by apply Pn]. }
      assert (kinj h Ξn) as Kn by (apply (kinj_of_inj h P); [done|exact Pn]).
      assert (∀ X : held, (∀ o, o ∈ dom X → o = b ∨ o = b' ∨ o ∈ dom (Ξc ∪ Ξn)) → kinj h X) as KP.
      { intros X HXd. apply (kinj_of_inj h P); [done|]. intros o Ho.
        destruct (HXd o Ho) as [->|[->|Ho']]; [apply HP; by left|apply HP; by left|by apply Pcn]. }
      assert (gren h Ξc ##ₘ gren h Ξn) as Dgn.
      { apply map_disjoint_dom. rewrite (gren_dom h Ξc Kc), (gren_dom h Ξn Kn).
        intros u Hu1 Hu2. apply elem_of_map in Hu1 as (u1 & -> & Hu1). apply elem_of_map in Hu2 as (u2 & Eu & Hu2).
        assert (u1 = u2) as <-.
        { apply Hi; [apply HP; left; by rewrite <-Dc|by apply Pn|done]. }
        destruct (Hn u1 Hu2) as (_ & _ & No). apply No. by rewrite <-Dc. }
      exists (hforget D (gren h Ξn)). split.
      + intros k Hk1. apply dom_hforget in Hk1. rewrite (gren_dom h Ξn Kn) in Hk1.
        apply elem_of_map in Hk1 as (k0 & -> & Hk0). destruct (Hn k0 Hk0) as (HC0 & HM0 & N0).
        split_and!.
        * rewrite ech_gch by done. by apply HC.
        * apply ech_mchans. apply ech_mchans in HM0 as [HM0|HM0]; [left; by apply elem_of_map_2|right].
          rewrite <-Hd. by apply elem_of_map_2.
        * intros Z. apply dom_hforget in Z. rewrite (gren_dom h Ξ Hk) in Z. apply elem_of_map in Z as (u & Eu & Hu).
          apply N0. assert (k0 = u) as ->; [|done]. apply Hi; [by apply Pn|apply HP; by left|done].
      + rewrite !gren_insert, <-Ebb, !hforget_insert_sres, gren_union, hforget_union_disj; [done|..].
        all: try exact Dgn.
        all: apply KP; intros o Ho; rewrite ?dom_insert_L, ?elem_of_union, ?elem_of_singleton in Ho; tauto.
  Qed.

  Lemma hnext_fsend Cp Cq D h i j b w w2 Ξ Ξ' (P : cend → Prop) :
    (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Ξ ∨ ech o ∈ Cp → P o) →
    dcomm h →
    (∀ o c, P o → c ∈ Cp → ech (h o) = gch h c → ech o = c) →
    (∀ c, c ∈ Cp → gch h c ∈ Cq) → D ⊆ Cq → D ## set_map (gch h) Cp → ech (h b) ∉ D →
    hnext Cp (EvSync i j (SSend b w)) Ξ Ξ' →
    hnext Cq (EvSync i j (SSend (h b) w2)) (hforget D (gren h Ξ)) (hforget D (gren h Ξ')).
  Proof.
    intros Hi HP Hd Hch HC HDq HDC HbD (Ξ0 & (Mw & S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ξc & E1 & E2 & Hw & Ha & Hb & Hc & Ξn & Hn & ->) & Hg).
    assert (∀ e, e ∈ Mw → P e) as HPw.
    { intros e He. apply HP. destruct (Hw e He) as [[en Ee]|[_ Hc0]]; [left; by eapply elem_of_dom_2|by right]. }
    pose proof (hlow_dom _ _ _ _ Ha) as Da. pose proof (hlow_dom _ _ _ _ Hb) as Db.
    pose proof Hc as (Dc & _). rewrite Da in Db. rewrite Db in Dc.
    set (Y := <[b := (i, ((sres, x⁺), (m.1, m)))]> (<[edual b := (j, ((sres, x'⁺), (m'.1, m')))]> (Ξc ∪ Ξn))).
    assert (∀ o, o ∈ dom Y → o ∈ dom Ξ ∨ ech o ∈ Cp) as DY.
    { intros o Ho. unfold Y in Ho. rewrite !dom_insert_L, dom_union_L, Dc in Ho.
      apply elem_of_union in Ho as [->%elem_of_singleton|Ho]; [left; by eapply elem_of_dom_2|].
      apply elem_of_union in Ho as [->%elem_of_singleton|Ho]; [left; by eapply elem_of_dom_2|].
      apply elem_of_union in Ho as [Ho|Ho]; [by left|right]. by destruct (Hn o Ho) as [? _]. }
    exists (hforget D (gren h Y)). split; last first.
    { apply (hghost_fuse Cp Cq D h Y Ξ' P); [done| |done|done|done|done|exact Hg].
      intros o [Ho|Ho]; apply HP; [by apply DY|by right]. }
    apply (hstep_fsync_send Cp Cq D h i j b (edual b) w2 Mw Ξ Ξa Ξb Ξc Ξn S0 x a m S0' x' a' m' P); done.
  Qed.
End hnext_gren.

(** The ghost step of a fusable configuration, renamed and forgotten. *)
Lemma ghost_fuse_ok h D Σ (pc : proc) Kq (Y Y' : held) : fuse_ok h D Σ pc →
  (∀ o, o ∈ dom Y → pheld Σ pc o) → (∀ c, c ∈ pc.1 → gch h c ∈ Kq) →
  hghost pc.1 Y Y' → hghost Kq (hforget D (gren h Y)) (hforget D (gren h Y')).
Proof.
  intros Hok HY HK. pose proof Hok as (Hd & Hi & _ & HDc & _).
  apply (hghost_fuse pc.1 Kq D h Y Y' (pheld Σ pc)); [apply Hi| |done| |done|done].
  - intros o [Ho|Ho]; [by apply HY|by right].
  - intros o c Ho Hc E. apply (fuse_chan h D Σ pc o c Hok); [by left|done|done].
Qed.

Lemma held_pheld_eqv C (Ξ0 : held) Σ (pc : proc) o : pc.1 = C → senv_eqv (mproj (hifc C Ξ0)) Σ → o ∈ dom Ξ0 →
  pheld Σ pc o.
Proof.
  intros HC Heq Ho. unfold pheld. rewrite HC. destruct (decide (ech o ∈ C)) as [Hc|Hc]; [by right|left].
  rewrite <-(senv_eqv_dom _ _ Heq), dom_mproj. by apply dom_hifc.
Qed.

Lemma notD_ok h D Σ (pc : proc) o : fuse_ok h D Σ pc → ech o ∈ pc.1 → ech (h o) ∉ D.
Proof.
  intros (Hd & _ & _ & HDc & _) Ho HD. apply (HDc _ HD). rewrite (ech_gch h o Hd). by apply elem_of_map_2.
Qed.

Lemma cghost_sub C ev : cghost C ev ⊆ cpost C ev.
Proof. unfold cghost. repeat case_match; set_solver. Qed.

Lemma istep_cpost_f q ev q' : istep q ev q' → cpost q.1 ev = q'.1.
Proof. intros Hst. inversion Hst as [C M i α e e' _ _ Hb| | | | | | | |]; subst; simpl; try done. by destruct Hb as [-> | ->]. Qed.

(** A link renames the dual of its restricted end. *)
Lemma lookup_kmapr_csub {Y} b1 b2 (X : gmap cend Y) k : b1 ∉ dom X → b2 ∉ dom X → b1 ≠ b2 →
  kmapr (csub b1 b2) X !! k = if decide (k = b2) then X !! edual b1 else if decide (k = edual b1) then None else X !! k.
Proof.
  intros N1 N2 Nb. change (kmapr (csub b1 b2) X) with (gren (csub b1 b2) X).
  assert (∀ o, o ∈ dom X → o ≠ b1 ∧ o ≠ b2) as HX by (intros o Ho; split; intros ->; done).
  assert (∀ o, o ≠ b1 → o ≠ b2 → csub b1 b2 o = if decide (o = edual b1) then b2 else o) as Hc.
  { intros o N1' N2'. unfold csub. case_decide; [done|]. by rewrite decide_False. }
  assert (kinj (csub b1 b2) X) as Hk.
  { intros o1 o2 v1 v2 H1 H2 E. apply elem_of_dom_2 in H1, H2.
    destruct (HX o1 H1) as [A1 A2], (HX o2 H2) as [B1 B2].
    rewrite (Hc o1 A1 A2), (Hc o2 B1 B2) in E.
    destruct (decide (o1 = edual b1)), (decide (o2 = edual b1)); subst; congruence. }
  destruct (gren (csub b1 b2) X !! k) as [v|] eqn:E.
  - destruct (gren_lookup_inv _ _ _ _ E) as (o & -> & Ho).
    assert (o ≠ b1 ∧ o ≠ b2) as [A1 A2] by (apply HX; by eapply elem_of_dom_2).
    rewrite (Hc o A1 A2). destruct (decide (o = edual b1)) as [->|Ne]; [by rewrite decide_True|].
    rewrite decide_False by done. by rewrite decide_False.
  - case_decide as E1; [|case_decide as E2; [done|]].
    + subst k. destruct (X !! edual b1) as [v|] eqn:Ev; [|done].
      destruct (decide (b2 = edual b1)) as [Eb|Eb].
      * rewrite <-Eb in Ev. by apply elem_of_dom_2 in Ev.
      * pose proof (gren_lookup (csub b1 b2) X (edual b1) v Hk Ev) as G.
        assert (csub b1 b2 (edual b1) = b2) as Ec by (unfold csub; by rewrite decide_True).
        rewrite Ec in G. congruence.
    + destruct (X !! k) as [v|] eqn:Ev; [|done]. pose proof (gren_lookup (csub b1 b2) X k v Hk Ev) as G.
      assert (k ≠ b1) as N3 by (intros ->; by apply elem_of_dom_2 in Ev).
      assert (k ≠ b2) as N4 by (intros ->; by apply elem_of_dom_2 in Ev).
      rewrite (Hc k N3 N4), decide_False in G by done. congruence.
Qed.

Lemma kinj_csub {Y} b1 b2 (X : gmap cend Y) : b1 ∉ dom X → b2 ∉ dom X → kinj (csub b1 b2) X.
Proof.
  intros N1 N2 o1 o2 v1 v2 H1 H2 E. apply elem_of_dom_2 in H1, H2.
  assert (∀ o, o ≠ b1 → o ≠ b2 → csub b1 b2 o = if decide (o = edual b1) then b2 else o) as Hc.
  { intros o N1' N2'. unfold csub. case_decide; [done|]. by rewrite decide_False. }
  assert (o1 ≠ b1 ∧ o1 ≠ b2) as [A1 A2] by (split; intros ->; done).
  assert (o2 ≠ b1 ∧ o2 ≠ b2) as [B1 B2] by (split; intros ->; done).
  rewrite (Hc o1 A1 A2), (Hc o2 B1 B2) in E.
  destruct (decide (o1 = edual b1)), (decide (o2 = edual b1)); subst; congruence.
Qed.

Lemma hlinkok_sym i o1 o2 (Ξ : held) : hlinkok i o1 o2 Ξ → hlinkok i o2 o1 Ξ.
Proof.
  intros (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & Hs & L1 & L2).
  exists S2, S1, x‾, a2, m2, a1, m1. rewrite pt_dual_dual. split_and!; [done|done| |done|done].
  apply ssub_dual in Hs. by rewrite dual_involutive in Hs.
Qed.

(** The interface after an internal link of p: the removed end's dual
    gives its entry to the other end, at the same point and an
    equivalent protocol. *)
Lemma link_ifc_eqv T (C : gset chan) M0 (Ξ : held) i b1 b2 S1 S2 x a1 m1 a2 m2 S' : hok T (C, M0) Ξ → ech b1 ∈ C →
  Ξ !! b1 = Some (i, ((S1, x), (a1, m1))) → Ξ !! b2 = Some (i, ((S2, x‾), (a2, m2))) →
  (ech b2 ∉ C → ssub S2 S') → b1 ≠ b2 →
  senv_eqv (mproj (hifc (C ∖ {[ech b1]}) (kmapr (csub b1 b2) (delete b1 (delete b2 (hsty1 (edual b1) S' Ξ))))))
    (mproj (hifc C Ξ)).
Proof.
  intros Hok Hb1 E1 E2 Hrl Nb.
  set (Ξs := hsty1 (edual b1) S' Ξ).
  assert (∀ o, o ≠ edual b1 → Ξs !! o = Ξ !! o) as Hs1.
  { intros o No. unfold Ξs, hsty1. by rewrite lookup_alter_ne by (by apply not_eq_sym). }
  assert (Ξs !! edual b1 = (λ he : hentry, (he.1, ((S', he.2.1.2), he.2.2))) <$> Ξ !! edual b1) as Hs2.
  { unfold Ξs, hsty1. apply lookup_alter_eq. }
  assert (b1 ∉ dom (delete b1 (delete b2 Ξs))) as D1 by (rewrite !dom_delete_L; set_solver).
  assert (b2 ∉ dom (delete b1 (delete b2 Ξs))) as D2 by (rewrite !dom_delete_L; set_solver).
  intros o. rewrite !lookup_mproj_hifc, !lookup_hfst, lookup_kmapr_csub by done.
  destruct (decide (o = b2)) as [->|Nob2].
  - destruct (decide (b2 = edual b1)) as [Eb|Eb].
    + assert (delete b1 (delete b2 Ξs) !! edual b1 = None) as ->.
      { rewrite <-Eb. rewrite lookup_delete_ne by done. apply lookup_delete_eq. }
      rewrite (decide_True (P := ech b2 ∈ C)) by (rewrite Eb, ech_edual; done). simpl. case_decide; constructor.
    + rewrite lookup_delete_ne by (intros E; by apply (edual_ne b1)).
      rewrite lookup_delete_ne by done.
      destruct (decide (ech b2 ∈ C)) as [Hc|Hc].
      * rewrite decide_True; [constructor|]. apply elem_of_difference. split; [done|].
        rewrite elem_of_singleton. intros E. apply ech_eq in E as [E|E]; [done|]. apply Eb. by rewrite E, edual_edual.
      * rewrite decide_False by set_solver. rewrite E2, Hs2. simpl.
        pose proof (hk_restr Hok b1 Hb1 (elem_of_dom_2 _ _ _ E1)) as Hd1. apply elem_of_dom in Hd1 as [[i' [[S1' x'] fm']] E1'].
        pose proof (hk_dual Hok b1 i i' S1 x S1' x' (a1, m1) fm' Hb1 E1 E1') as ->.
        rewrite E1'. simpl. constructor. split; [done|]. simpl.
        apply seqv_sym. exact (ssub_df _ _ (Hrl Hc)).
  - destruct (decide (o = edual b1)) as [->|Nob1].
    + rewrite ech_edual. rewrite (decide_True (P := ech b1 ∈ C)) by done.
      rewrite (decide_False (P := ech b1 ∈ C ∖ {[ech b1]})) by set_solver.
      constructor.
    + destruct (decide (o = b1)) as [->|Nob].
      * rewrite (decide_True (P := ech b1 ∈ C)) by done.
        rewrite (decide_False (P := ech b1 ∈ C ∖ {[ech b1]})) by set_solver.
        rewrite lookup_delete_eq. constructor.
      * rewrite lookup_delete_ne by done. rewrite lookup_delete_ne by done. rewrite (Hs1 o Nob1).
        assert (ech o ≠ ech b1) as Ne.
        { intros E. apply ech_eq in E as [E|E]; [apply Nob; by rewrite E|apply Nob1; by rewrite E, edual_edual]. }
        rewrite (decide_ext (ech o ∈ C ∖ {[ech b1]}) (ech o ∈ C)) by set_solver.
        case_decide; [constructor|]. destruct (Ξ !! o); simpl; constructor. split; [done|apply seqv_refl].
Qed.

(** The held ends after a link, renamed. *)
Lemma link_gren h h' b1 b2 y1 y2 (Ξ : held) : kinj h Ξ → b1 ∈ dom Ξ → b2 ∈ dom Ξ → b1 ≠ b2 →
  ({[y1]} ∪ {[y2]} : gset cend) = {[h b1]} ∪ {[h b2]} →
  (∀ o, o ∈ dom Ξ → o ≠ b1 → o ≠ b2 → h' (csub b1 b2 o) = csub y1 y2 (h o)) →
  gren h' (kmapr (csub b1 b2) (delete b1 (delete b2 Ξ))) = kmapr (csub y1 y2) (delete y1 (delete y2 (gren h Ξ))).
Proof.
  intros Hk Hb1 Hb2 Nb Ey Hpt.
  set (X := delete b1 (delete b2 Ξ)).
  assert (dom X = dom Ξ ∖ ({[b1]} ∪ {[b2]})) as DX by (unfold X; rewrite !dom_delete_L; set_solver).
  assert (kinj h X) as KX by (apply (kinj_dom h Ξ); [rewrite DX; set_solver|done]).
  assert (h b1 ≠ h b2) as Nh.
  { intros E. apply Nb. apply elem_of_dom in Hb1 as [v1 V1], Hb2 as [v2 V2]. exact (Hk _ _ _ _ V1 V2 E). }
  assert (delete y1 (delete y2 (gren h Ξ)) = gren h X) as EX.
  { assert (delete y1 (delete y2 (gren h Ξ)) = delete (h b1) (delete (h b2) (gren h Ξ))) as ->.
    { apply upair_cases' in Ey as [[-> ->]|[-> ->]]; [done|apply delete_delete]. }
    unfold X. rewrite gren_delete, gren_delete; [done|done|done| |].
    - apply (kinj_dom h Ξ); [rewrite dom_delete_L; set_solver|done].
    - rewrite dom_delete_L. set_solver. }
  rewrite EX.
  assert (∀ o, o ∈ dom X → o ∈ dom Ξ ∧ o ≠ b1 ∧ o ≠ b2) as HX by (intros o; rewrite DX; set_solver).
  assert (y1 ∉ dom (gren h X) ∧ y2 ∉ dom (gren h X)) as [Y1 Y2].
  { rewrite gren_dom by done. apply upair_cases' in Ey as [[-> ->]|[-> ->]]; split; intros (o & Eo & Ho)%elem_of_map;
      destruct (HX o Ho) as (Ho' & No1 & No2); apply elem_of_dom in Ho' as [v V];
      first [apply elem_of_dom in Hb1 as [v1 V1]; apply No1; exact (Hk _ _ _ _ V V1 (eq_sym Eo))
            |apply elem_of_dom in Hb2 as [v2 V2]; apply No2; exact (Hk _ _ _ _ V V2 (eq_sym Eo))]. }
  assert (kinj (csub b1 b2) X) as K1 by (apply kinj_csub; rewrite DX; set_solver).
  assert (kinj (csub y1 y2) (gren h X)) as K2 by (by apply kinj_csub).
  assert (kinj h' (gren (csub b1 b2) X)) as K3.
  { intros k1 k2 v1 v2 H1 H2 E. destruct (gren_lookup_inv _ _ _ _ H1) as (o1 & -> & O1).
    destruct (gren_lookup_inv _ _ _ _ H2) as (o2 & -> & O2).
    destruct (HX o1 (elem_of_dom_2 _ _ _ O1)) as (P1 & A1 & B1).
    destruct (HX o2 (elem_of_dom_2 _ _ _ O2)) as (P2 & A2 & B2).
    rewrite (Hpt o1 P1 A1 B1), (Hpt o2 P2 A2 B2) in E.
    assert (h o1 = h o2) as E' by (apply (K2 (h o1) (h o2) v1 v2); [by apply gren_lookup|by apply gren_lookup|done]).
    by rewrite (KX o1 o2 v1 v2 O1 O2 E'). }
  change (kmapr (csub b1 b2) X) with (gren (csub b1 b2) X).
  change (kmapr (csub y1 y2) (gren h X)) with (gren (csub y1 y2) (gren h X)).
  rewrite !gren_gren by done. apply gren_ext. intros o Ho. simpl. destruct (HX o Ho) as (P & A & B). by apply Hpt.
Qed.
(** Both entries of the channel c, where present, are related by P. *)
Definition hpairedP (P : mentry → mentry → Prop) (c : chan) (Ξ : held) : Prop :=
  ∀ o he he', ech o = c → Ξ !! o = Some he → Ξ !! edual o = Some he' → P he.2 he'.2.

(** Both entries of the channel c, where present, make a pair. *)
Definition hpaired (c : chan) (Ξ : held) : Prop := hpairedP (mpair) c Ξ.

Lemma hpairedP_sub P c (Ξ Ξ' : held) : Ξ' ⊆ Ξ → hpairedP P c Ξ → hpairedP P c Ξ'.
Proof. intros Hs H o he he' Ho E1 E2. apply (H o); [done|by eapply lookup_weaken..]. Qed.

Lemma hpaired_sub c (Ξ Ξ' : held) : Ξ' ⊆ Ξ → hpaired c Ξ → hpaired c Ξ'.
Proof. apply hpairedP_sub. Qed.

(** A link of y1 and y2 pairs the dual of y1, now named y2, with the
    dual of y2, when the two make a pair ([hpaired_link_pair]); the
    other channels keep their pairs. *)
Lemma hpairedP_link (P : mentry → mentry → Prop) (Psym : ∀ a b, P a b → P b a) (Ξ : held) y1 y2 : y1 ≠ y2 →
  ∀ c, (c ≠ ech y1 → c ≠ ech y2 → hpairedP P c Ξ) →
    (c = ech y2 → ech y1 ≠ ech y2 → ∀ he1 he2, Ξ !! edual y1 = Some he1 → Ξ !! edual y2 = Some he2 →
       P he1.2 he2.2) →
    hpairedP P c (kmapr (csub y1 y2) (delete y1 (delete y2 Ξ))).
Proof.
  intros Ny c Pc Hch'.
  set (X := delete y1 (delete y2 Ξ)).
  assert (y1 ∉ dom X ∧ y2 ∉ dom X) as [N1 N2] by (unfold X; rewrite !dom_delete_L; set_solver).
  assert (∀ k, X !! k = if decide (k = y1 ∨ k = y2) then None else Ξ !! k) as LX.
  { intros k. unfold X. case_decide as Hk; [destruct Hk as [->| ->]; [apply lookup_delete_eq|]|].
    - rewrite lookup_delete_ne by done. apply lookup_delete_eq.
    - rewrite !lookup_delete_ne; [done|..]; intros ->; tauto. }
  assert (∀ k, kmapr (csub y1 y2) X !! k =
    if decide (k = y2) then X !! edual y1 else if decide (k = edual y1) then None else X !! k) as LK
    by (intros k; by apply lookup_kmapr_csub).
  assert (∀ k, k = y1 ∨ k = y2 → X !! k = None) as LX0 by (intros k Hk; rewrite LX; by rewrite decide_True).
  assert (∀ k, k ≠ y1 → k ≠ y2 → X !! k = Ξ !! k) as LX1 by (intros k A B; rewrite LX; rewrite decide_False; [done|tauto]).
  destruct (decide (ech y1 = ech y2)) as [Ec|Ec].
  { (* both ends of one channel: the link deletes them, nothing is renamed *)
    apply ech_eq in Ec as [Ec|Ec]; [done|]. subst y2.
    assert (kmapr (csub y1 (edual y1)) X = X) as EX.
    { apply map_eq. intros k. rewrite (LK k). destruct (decide (k = edual y1)) as [->|A]; [by rewrite (LX0 (edual y1)) by tauto|done]. }
    rewrite EX. destruct (decide (c = ech y1)) as [->|Nc].
    - intros o he he' Ho F1 _. rewrite LX0 in F1; [done|]. symmetry in Ho. by apply ech_eq.
    - apply (hpairedP_sub P c Ξ); [unfold X; etrans; apply delete_subseteq|]. apply Pc; [done|by rewrite ech_edual]. }
  assert (edual y1 ≠ y1 ∧ edual y1 ≠ y2) as [Nd1 Nd2].
  { split; [apply edual_ne|]. intros E. apply Ec. by rewrite <-E, ech_edual. }
  assert (edual y2 ≠ y1 ∧ edual y2 ≠ y2 ∧ edual y2 ≠ edual y1) as (Nd3 & Nd4 & Nd5).
  { split_and!; [intros E; apply Ec; by rewrite <-E, ech_edual|apply edual_ne|intros E; by apply edual_inj in E]. }
  assert (kmapr (csub y1 y2) X !! y2 = Ξ !! edual y1) as Q3.
  { rewrite LK, decide_True by done. by apply LX1. }
  assert (kmapr (csub y1 y2) X !! edual y2 = Ξ !! edual y2) as Q4.
  { rewrite LK, !decide_False by done. by apply LX1. }
  assert (∀ k, ech k = ech y1 → kmapr (csub y1 y2) X !! k = None) as Q12.
  { intros k Ek. symmetry in Ek. apply ech_eq in Ek as [->| ->].
    - rewrite LK, decide_False by (intros E; by apply Ny). rewrite decide_False by (intros E; by apply Nd1).
      apply LX0. by left.
    - rewrite LK, decide_False by (intros E; by apply Nd2). by rewrite decide_True. }
  assert (∀ k, ech k ≠ ech y1 → ech k ≠ ech y2 → kmapr (csub y1 y2) X !! k = Ξ !! k) as Q5.
  { intros k A B. rewrite LK, decide_False by (intros ->; done). rewrite decide_False by (intros ->; apply A; by rewrite ech_edual).
    apply LX1; intros ->; done. }
  destruct (Ξ !! edual y1) as [he1|] eqn:F1'; [|].
  2:{ intros o he he' Ho F1 F2. destruct (decide (ech o = ech y1)) as [Eo|Eo]; [by rewrite Q12 in F1|].
      destruct (decide (ech o = ech y2)) as [Eo2|Eo2].
      - symmetry in Eo2. apply ech_eq in Eo2 as [->| ->]; [by rewrite Q3 in F1|]. rewrite edual_edual, Q3 in F2. done.
      - rewrite Q5 in F1 by done. rewrite Q5 in F2 by (rewrite ech_edual; done). subst c; apply (Pc Eo Eo2 o); done. }
  intros o he he' Ho F1 F2. destruct (decide (ech o = ech y1)) as [Eo|Eo]; [by rewrite Q12 in F1|].
  destruct (decide (ech o = ech y2)) as [Eo2|Eo2].
  - assert (∀ he2, Ξ !! edual y2 = Some he2 → P he1.2 he2.2) as Hch.
    { intros he2 F2'. apply (Hch' (eq_trans (eq_sym Ho) Eo2) Ec he1 he2 eq_refl F2'). }
    symmetry in Eo2. apply ech_eq in Eo2 as [->| ->].
    + rewrite Q3 in F1. rewrite Q4 in F2. injection F1 as <-. by apply Hch.
    + rewrite Q4 in F1. rewrite edual_edual, Q3 in F2. injection F2 as <-. apply Psym. by apply Hch.
  - rewrite Q5 in F1 by done. rewrite Q5 in F2 by (rewrite ech_edual; done). subst c; apply (Pc Eo Eo2 o); done.
Qed.

Lemma hpaired_link (Ξ : held) y1 y2 : y1 ≠ y2 →
  ∀ c, (c ≠ ech y1 → c ≠ ech y2 → hpaired c Ξ) →
    (c = ech y2 → ech y1 ≠ ech y2 → ∀ he1 he2, Ξ !! edual y1 = Some he1 → Ξ !! edual y2 = Some he2 →
       mpair he1.2 he2.2) →
    hpaired c (kmapr (csub y1 y2) (delete y1 (delete y2 Ξ))).
Proof. apply hpairedP_link. apply mpair_sym. Qed.

(** The pairs of a fusion read on the fused held ends. *)
Lemma hdpairs_of_pairedi h D (Ξ : held) : kinj h Ξ → (∀ c, c ∈ D → hpairedP (mpairi) c (gren h Ξ)) → hdpairs h D Ξ.
Proof.
  intros Hk H o o' he he' HD Eo F1 F2. apply (H (ech (h o)) HD (h o)); [done|by apply gren_lookup|].
  rewrite <-Eo. by apply gren_lookup.
Qed.

Lemma hdpairs_of_paired h D (Ξ : held) : kinj h Ξ → (∀ c, c ∈ D → hpaired c (gren h Ξ)) → hdpairs h D Ξ.
Proof.
  intros Hk H. apply hdpairs_of_pairedi; [done|]. intros c Hc o he he' Ho F1 F2. left. by apply (H c Hc o).
Qed.

Lemma hpaired_hsty1 (P : mentry → mentry → Prop) c o S (X : held) : ech o ≠ c → hpairedP P c X → hpairedP P c (hsty1 o S X).
Proof.
  intros Ho H o' he he' Ho' F1 F2. unfold hsty1 in F1, F2.
  rewrite lookup_alter_ne in F1 by (intros ->; done).
  rewrite lookup_alter_ne in F2 by (intros E; apply Ho; by rewrite E, ech_edual).
  exact (H o' he he' Ho' F1 F2).
Qed.

(** The pairs after a link of y1 and y2, read through the new map. *)
Lemma hdpairs_link y1 y2 h' D' (Ξp' X : held) : y1 ≠ y2 → kinj h' Ξp' →
  gren h' Ξp' = kmapr (csub y1 y2) (delete y1 (delete y2 X)) →
  (∀ c, c ∈ D' → c ≠ ech y1 → c ≠ ech y2 → hpairedP (mpairi) c X) →
  (ech y2 ∈ D' → ech y1 ≠ ech y2 → ∀ he1 he2, X !! edual y1 = Some he1 → X !! edual y2 = Some he2 →
     mpairi he1.2 he2.2) →
  hdpairs h' D' Ξp'.
Proof.
  intros Ny Hk' EG HP Hch. apply hdpairs_of_pairedi; [done|]. intros c Hc. rewrite EG.
  apply hpairedP_link; [apply mpairi_sym|done|by apply HP|]. intros ->. by apply Hch.
Qed.

(** The protocol of a held end set to its own protocol. *)
Lemma hsty1_id o (Ξ : held) he : Ξ !! o = Some he → hsty1 o he.2.1.1 Ξ = Ξ.
Proof.
  intros E. unfold hsty1. apply map_eq. intros k. destruct (decide (k = o)) as [->|Nk].
  - rewrite lookup_alter_eq, E. simpl. by destruct he as [t [[S x] fm]].
  - by rewrite lookup_alter_ne by (by apply not_eq_sym).
Qed.

Lemma hsty1_none o S (Ξ : held) : Ξ !! o = None → hsty1 o S Ξ = Ξ.
Proof.
  intros E. unfold hsty1. apply map_eq. intros k. destruct (decide (k = o)) as [->|Nk].
  - by rewrite lookup_alter_eq, E.
  - by rewrite lookup_alter_ne by (by apply not_eq_sym).
Qed.

(** The τ link on the fused held ends: the maps it produces. *)
Lemma kmapr_csub_id {Y} y1 y2 (X : gmap cend Y) : (∀ k, k ∈ dom X → ech k ≠ ech y1) → kmapr (csub y1 y2) X = X.
Proof.
  intros H. change (kmapr (csub y1 y2) X) with (gren (csub y1 y2) X). apply gren_id. intros o Ho. by apply csub_ne, H.
Qed.

Lemma filter_ech_delete (X : held) o :
  filter (λ oe : cend * hentry, ech oe.1 ≠ ech o) X = delete o (delete (edual o) X).
Proof.
  apply map_eq. intros k. rewrite map_lookup_filter. destruct (decide (k = o)) as [->|N1].
  - rewrite lookup_delete_eq. destruct (X !! o); simpl; [|done]. rewrite option_guard_False; [done|simpl; tauto].
  - rewrite lookup_delete_ne by done. destruct (decide (k = edual o)) as [->|N2].
    + rewrite lookup_delete_eq. destruct (X !! edual o); simpl; [|done]. rewrite option_guard_False; [done|].
      simpl. rewrite ech_edual. tauto.
    + rewrite lookup_delete_ne by done. destruct (X !! k); simpl; [|done]. rewrite option_guard_True; [done|].
      simpl. intros E. apply ech_eq in E as [E|E]; [done|]. apply N2. by rewrite E, edual_edual.
Qed.

Lemma filter_ech_none (X : held) c : (∀ k, k ∈ dom X → ech k ≠ c) → filter (λ oe : cend * hentry, ech oe.1 ≠ c) X = X.
Proof. intros H. apply map_filter_id. intros k he E. simpl. apply H. by eapply elem_of_dom_2. Qed.

Lemma hforget_insert_idle K (X : held) o he : ech o ∈ K → idle he.2.1.1 → hforget K (<[o := he]> X) = delete o (hforget K X).
Proof.
  intros Ho Hi. apply map_eq. intros k. rewrite lookup_hforget. destruct (decide (k = o)) as [->|Nk].
  - rewrite lookup_insert_eq, lookup_delete_eq. simpl. by rewrite !decide_True.
  - rewrite lookup_insert_ne, lookup_delete_ne by done. by rewrite lookup_hforget.
Qed.

Lemma hforget_hsty1_out K (X : held) o S : ech o ∉ K → hforget K (hsty1 o S X) = hsty1 o S (hforget K X).
Proof.
  intros Ho. apply map_eq. intros k. unfold hsty1. rewrite lookup_hforget. destruct (decide (k = o)) as [->|Nk].
  - rewrite !lookup_alter_eq, lookup_hforget. destruct (X !! o); simpl; [|done]. by rewrite !decide_False.
  - rewrite !lookup_alter_ne by done. by rewrite lookup_hforget.
Qed.

Lemma hforget_hsty1_live K (X : held) o S : ech o ∈ K → ¬ idle S → (∀ he, X !! o = Some he → ¬ idle he.2.1.1) →
  hforget K (hsty1 o S X) = hsty1 o sres (hforget K X).
Proof.
  intros Ho HS HX. apply map_eq. intros k. unfold hsty1. rewrite lookup_hforget. destruct (decide (k = o)) as [->|Nk].
  - rewrite !lookup_alter_eq, lookup_hforget. destruct (X !! o) as [he|] eqn:E; simpl; [|done].
    pose proof (HX he eq_refl). repeat case_decide; simpl; try done; exfalso; naive_solver.
  - rewrite !lookup_alter_ne by done. by rewrite lookup_hforget.
Qed.

Lemma hforget_hsty1_idle K (X : held) o S : ech o ∈ K → idle S → hforget K (hsty1 o S X) = delete o (hforget K X).
Proof.
  intros Ho HS. apply map_eq. intros k. unfold hsty1. rewrite lookup_hforget. destruct (decide (k = o)) as [->|Nk].
  - rewrite lookup_alter_eq, lookup_delete_eq. destruct (X !! o); simpl; [|done]. by rewrite !decide_True.
  - rewrite lookup_alter_ne, lookup_delete_ne by done. by rewrite lookup_hforget.
Qed.

Lemma hforget_add_sres K c (X : held) : (∀ o he, X !! o = Some he → ech o = c → he.2.1.1 = sres) →
  hforget (K ∪ {[c]}) X = hforget K X.
Proof.
  intros H. apply map_eq. intros k. rewrite !lookup_hforget. destruct (X !! k) as [he|] eqn:E; simpl; [|done].
  pose proof sres_live. destruct (decide (ech k = c)) as [Ek|Ek].
  - destruct he as [t [[S x] fm]]. pose proof (H k _ E Ek) as ES. simpl in ES. subst S. simpl.
    repeat case_decide; try done; set_solver.
  - repeat case_decide; try done; set_solver.
Qed.

Lemma hforget_insert_live K (X : held) o t S x fm : ech o ∈ K → ¬ idle S →
  hforget K (<[o := (t, ((S, x), fm))]> X) = <[o := (t, ((sres, x), fm))]> (hforget K X).
Proof.
  intros Ho HS. apply map_eq. intros k. rewrite lookup_hforget. destruct (decide (k = o)) as [->|Nk].
  - rewrite !lookup_insert_eq. simpl. by rewrite decide_True, decide_False.
  - rewrite !lookup_insert_ne by done. by rewrite lookup_hforget.
Qed.

Lemma hsty1_sres o (X : held) he : X !! o = Some he → he.2.1.1 = sres → hsty1 o sres X = X.
Proof. intros E Hs. rewrite <-Hs. by apply hsty1_id. Qed.

Lemma idle_unfold_ne S S0 : unfoldS S = S0 → S0 ≠ SSkip → ¬ idle S.
Proof. unfold idle. intros -> N E. by apply N. Qed.

Lemma ssub_idle S S' : idle S → idle S' → ssub S S'.
Proof. intros H1 H2 [|n]; [done|]. simpl. unfold sub_step. apply idle_hd in H1, H2. by rewrite H1, H2. Qed.

Lemma delete_hsty1 o S (X : held) : delete o (hsty1 o S X) = delete o X.
Proof.
  apply map_eq. intros k. destruct (decide (k = o)) as [->|Nk]; [by rewrite !lookup_delete_eq|].
  rewrite !lookup_delete_ne by done. unfold hsty1. by rewrite lookup_alter_ne by done.
Qed.

Lemma hforget_minus_del K o (X : held) :
  delete o (delete (edual o) (hforget (K ∖ {[ech o]}) X)) = delete o (delete (edual o) (hforget K X)).
Proof.
  apply map_eq. intros k. destruct (decide (k = o)) as [->|N1]; [by rewrite !lookup_delete_eq|].
  rewrite !(lookup_delete_ne _ o k) by done. destruct (decide (k = edual o)) as [->|N2]; [by rewrite !lookup_delete_eq|].
  rewrite !lookup_delete_ne by done. apply hforget_lookup_ext.
  assert (ech k ≠ ech o) as Ne.
  { intros E. symmetry in E. apply ech_eq in E as [E|E]; [by apply N1|by apply N2]. }
  set_solver.
Qed.

Lemma hforget_minus_sty K o (X : held) he : X !! edual o = Some he → ¬ idle he.2.1.1 → ech o ∈ K →
  delete o (hforget (K ∖ {[ech o]}) X) = delete o (hsty1 (edual o) he.2.1.1 (hforget K X)).
Proof.
  intros E Hi HK. apply map_eq. intros k. destruct (decide (k = o)) as [->|N1]; [by rewrite !lookup_delete_eq|].
  rewrite !lookup_delete_ne by done. unfold hsty1. destruct (decide (k = edual o)) as [->|N2].
  - rewrite lookup_alter_eq. rewrite !lookup_hforget, E. simpl. rewrite ech_edual.
    rewrite decide_False by set_solver. rewrite decide_True by done. rewrite decide_False by done. simpl.
    by destruct he as [? [[? ?] ?]].
  - rewrite lookup_alter_ne by done. apply hforget_lookup_ext.
    assert (ech k ≠ ech o) as Ne.
    { intros E'. symmetry in E'. apply ech_eq in E'. destruct E' as [E'|E']; [by apply N1|by apply N2]. }
    set_solver.
Qed.

Lemma idle_dual_f S : idle (dual S) ↔ idle S.
Proof.
  unfold idle. rewrite <-dual_unfoldS. split; [|intros ->; done].
  intros H. rewrite <-(dual_involutive (unfoldS S)), H. done.
Qed.

Lemma pt_dual_ne x : x‾ ≠ x.
Proof. destruct x as [a b c]. unfold pt_dual. simpl. intros E. injection E. destruct b; discriminate. Qed.

Lemma hlinkok_ne i o1 o2 (Ξ : held) : hlinkok i o1 o2 Ξ → o1 ≠ o2.
Proof.
  intros (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & _) <-.
  assert (x = x‾) as E by congruence. by apply (pt_dual_ne x).
Qed.
Lemma hsend_out_gren h (Cp Cq D : gset chan) i (Ξ : held) Ψout (P : cend → Prop) :
  (∀ o1 o2, P o1 → P o2 → h o1 = h o2 → o1 = o2) → (∀ o, o ∈ dom Ξ → P o) → (∀ e, e ∈ dom Ψout → P e) →
  (∀ k, ech k ∈ Cp → ech (h k) ∈ Cq) → D ⊆ Cq →
  hsend_out Cp i Ξ Ψout → hsend_out Cq i (hforget D (gren h Ξ)) (mren h Ψout).
Proof.
  intros Hi HP HPw Hf HD H.
  assert (kinj h Ψout) as Ko by (apply (kinj_of_inj h P); [done|intros o Ho; by apply HPw]).
  assert (kinj h Ξ) as Hk by (apply (kinj_of_inj h P); done).
  - intros e en He Hfe. apply hforget_lookup_Some in He as (he0 & He & Hc).
    destruct (gren_lookup_inv _ _ _ _ He) as (o & -> & Ho).
    rewrite gren_dom in Hfe by done. apply elem_of_map in Hfe as (o' & Eo & Ho').
    assert (o' = o) as -> by (apply Hi; [by apply HPw|apply HP; by eapply elem_of_dom_2|done]).
    destruct Hc as [[HK <-]|(HK & Hid & Ee)].
    + destruct (H o en Ho Ho') as (S & a' & E' & H1 & Ha). exists S, a'. split_and!; [by apply gren_lookup| |done].
      intros Hq. apply H1. intros Hp. by apply Hq, Hf.
    + destruct he0 as [t0 en0]. simpl in Ee, Hid. injection Ee as <- ->.
      destruct (H o en0 Ho Ho') as (S & a' & E' & H1 & Ha). exists S, a'. split_and!; [by apply gren_lookup| |].
      * intros Hq. exfalso. apply Hq, HD, HK.
      * destruct Ha as [[Hi' _]|Ha]; [done|by right].
Qed.

Lemma cnt_of cm (P : mode → Prop) : (∀ N, cm = Some N → P N) → cnt cm P.
Proof. destruct cm; simpl; auto. Qed.
Lemma cm_cases (cm : option mode) : cm = None ∨ ∃ N, cm = Some N.
Proof. destruct cm; eauto. Qed.

(** ** The clauses of a fusion *)

(** ** Raising credits

    P at mode [Some N] is closed under raising the credits of held ends,
    within their tickets ([Pm_cup]). A fusion uses it where q fixes the
    decrement of a thread whose offer p reads at every level below. *)

Definition hcup (Ξ Ξ' : held) : Prop :=
  dom Ξ' = dom Ξ ∧ ∀ o t S x a m, Ξ !! o = Some (t, ((S, x), (a, m))) →
    ∃ a', Ξ' !! o = Some (t, ((S, x), (a', m))) ∧ fle a a' ∧ (fle a m.1 → fle a' m.1) ∧ (is_Some a → is_Some a').

Section cup_facts.
  Implicit Types (Ξ : held).

  Lemma hcup_refl Ξ : hcup Ξ Ξ.
  Proof. split; [done|]. intros o t S x a m E. exists a. split_and!; [done|apply fle_refl|done|done]. Qed.

  Lemma hcup_l Ξ Ξ' o he : hcup Ξ Ξ' → Ξ !! o = Some he →
    ∃ a', Ξ' !! o = Some (he.1, (he.2.1, (a', he.2.2.2))) ∧ fle he.2.2.1 a' ∧
      (fle he.2.2.1 he.2.2.2.1 → fle a' he.2.2.2.1) ∧ (is_Some he.2.2.1 → is_Some a').
  Proof. intros [_ H] E. destruct he as [t [[S x] [a m]]]. exact (H o t S x a m E). Qed.

  Lemma hcup_r Ξ Ξ' o he' : hcup Ξ Ξ' → Ξ' !! o = Some he' →
    ∃ a, Ξ !! o = Some (he'.1, (he'.2.1, (a, he'.2.2.2))) ∧ fle a he'.2.2.1 ∧
      (fle a he'.2.2.2.1 → fle he'.2.2.1 he'.2.2.2.1) ∧ (is_Some a → is_Some he'.2.2.1).
  Proof.
    intros [Hd H] E. assert (o ∈ dom Ξ) as [[t [[S x] [a m]]] L]%elem_of_dom by (rewrite <-Hd; by eapply elem_of_dom_2).
    destruct (H o t S x a m L) as (a' & E' & A1 & A2 & A3). rewrite E' in E. injection E as <-. by exists a.
  Qed.

  Lemma hcup_None Ξ Ξ' o : hcup Ξ Ξ' → Ξ !! o = None → Ξ' !! o = None.
  Proof. intros [Hd _] E. apply not_elem_of_dom. rewrite Hd. by apply not_elem_of_dom. Qed.

  Lemma hfst_cup Ξ Ξ' : hcup Ξ Ξ' → hfst Ξ' = hfst Ξ.
  Proof.
    intros Hc. apply map_eq. intros o. rewrite !lookup_hfst. destruct (Ξ !! o) as [he|] eqn:E.
    - destruct (hcup_l _ _ _ _ Hc E) as (a' & E' & _). by rewrite E'.
    - by rewrite (hcup_None _ _ _ Hc E).
  Qed.

  Lemma mproj_hifc_cup C Ξ Ξ' : hcup Ξ Ξ' → mproj (hifc C Ξ') = mproj (hifc C Ξ).
  Proof. intros Hc. apply mproj_hifc_hfst_eq. by rewrite (hfst_cup _ _ Hc). Qed.

  Lemma holds_cup Ξ Ξ' i o : hcup Ξ Ξ' → holds Ξ i o ↔ holds Ξ' i o.
  Proof.
    intros Hc. split.
    - intros [en E]. destruct (hcup_l _ _ _ _ Hc E) as (a' & E' & _). by eexists.
    - intros [en E]. destruct (hcup_r _ _ _ _ Hc E) as (a & E' & _). by eexists.
  Qed.

  Lemma hpt_cup Ξ Ξ' o : hcup Ξ Ξ' → hpt Ξ' o = hpt Ξ o.
  Proof.
    intros Hc. unfold hpt. destruct (Ξ !! o) as [he|] eqn:E.
    - destruct (hcup_l _ _ _ _ Hc E) as (a' & E' & _). by rewrite E'.
    - by rewrite (hcup_None _ _ _ Hc E).
  Qed.

  Lemma hcup_insert Ξ Ξ' k he : hcup Ξ Ξ' → hcup (<[k := he]> Ξ) (<[k := he]> Ξ').
  Proof.
    intros [Hd H]. split; [by rewrite !dom_insert_L, Hd|]. intros o t S x a m E.
    apply lookup_insert_Some in E as [[-> ->]|[Nk E]].
    - exists a. rewrite lookup_insert_eq. split_and!; [done|apply fle_refl|done|done].
    - destruct (H o t S x a m E) as (a' & E' & A). exists a'. by rewrite lookup_insert_ne.
  Qed.

  Lemma hcup_delete Ξ Ξ' k : hcup Ξ Ξ' → hcup (delete k Ξ) (delete k Ξ').
  Proof.
    intros [Hd H]. split; [by rewrite !dom_delete_L, Hd|]. intros o t S x a m E.
    apply lookup_delete_Some in E as [Nk E]. destruct (H o t S x a m E) as (a' & E' & A).
    exists a'. by rewrite lookup_delete_ne.
  Qed.

  Lemma hcup_filter Ξ Ξ' (A : gset cend) : hcup Ξ Ξ' →
    hcup (filter (λ oe : cend * hentry, oe.1 ∉ A) Ξ) (filter (λ oe : cend * hentry, oe.1 ∉ A) Ξ').
  Proof.
    intros Hc. split.
    - apply set_eq. intros o. rewrite !elem_of_dom. split.
      + intros [he' E]. apply map_lookup_filter_Some in E as [E HA]. destruct (hcup_r _ _ _ _ Hc E) as (a & E' & _).
        eexists. apply map_lookup_filter_Some. by split.
      + intros [he E]. apply map_lookup_filter_Some in E as [E HA]. destruct (hcup_l _ _ _ _ Hc E) as (a' & E' & _).
        eexists. apply map_lookup_filter_Some. by split.
    - intros o t S x a m E. apply map_lookup_filter_Some in E as [E HA].
      destruct (proj2 Hc o t S x a m E) as (a' & E' & B). exists a'. split; [|done].
      apply map_lookup_filter_Some. by split.
  Qed.

  Lemma hcup_union Ξ Ξ' (B : held) : hcup Ξ Ξ' → hcup (Ξ ∪ B) (Ξ' ∪ B).
  Proof.
    intros [Hd H]. split; [by rewrite !dom_union_L, Hd|]. intros o t S x a m E.
    rewrite lookup_union in E |- *. destruct (Ξ !! o) as [he|] eqn:L.
    - assert (Ξ !! o = Some (t, ((S, x), (a, m)))) as L'.
      { rewrite L. destruct (B !! o); simpl in E; by injection E as ->. }
      destruct (H o t S x a m L') as (a' & E' & A). exists a'. rewrite E'. by destruct (B !! o).
    - assert (Ξ' !! o = None) as L' by (apply not_elem_of_dom; rewrite Hd; by apply not_elem_of_dom).
      rewrite L'. exists a. destruct (B !! o); simpl in *; [|done]. split_and!; [done|apply fle_refl|done|done].
  Qed.

  Lemma hcup_hown Ξ Ξ' (M : gset cend) j : hcup Ξ Ξ' → hcup (hown M j Ξ) (hown M j Ξ').
  Proof.
    intros [Hd H]. split; [by rewrite !dom_hown, Hd|]. intros o t S x a m E.
    rewrite lookup_hown in E. destruct (Ξ !! o) as [[t0 en]|] eqn:L; [|done]. simpl in E.
    destruct en as [[S0 x0] [a0 m0]]. destruct (H o t0 S0 x0 a0 m0 L) as (a' & E' & A).
    rewrite lookup_hown, E'. simpl. case_decide; injection E as <- <- <- <- <-; by exists a'.
  Qed.

  Lemma hcup_kmapr_csub Ξ Ξ' o1 o2 : hcup Ξ Ξ' → o1 ∉ dom Ξ → o2 ∉ dom Ξ → o1 ≠ o2 →
    hcup (kmapr (csub o1 o2) Ξ) (kmapr (csub o1 o2) Ξ').
  Proof.
    intros Hc N1 N2 N12. pose proof Hc as [Hd _].
    assert (o1 ∉ dom Ξ' ∧ o2 ∉ dom Ξ') as [N1' N2'] by (by rewrite Hd).
    assert (∀ k, kmapr (csub o1 o2) Ξ !! k = Ξ !! (if decide (k = o2) then edual o1 else k) ∧
                 kmapr (csub o1 o2) Ξ' !! k = Ξ' !! (if decide (k = o2) then edual o1 else k) ∨
                 kmapr (csub o1 o2) Ξ !! k = None ∧ kmapr (csub o1 o2) Ξ' !! k = None) as LK.
    { intros k. rewrite !lookup_kmapr_csub by done. case_decide; [by left|]. case_decide; [by right|by left]. }
    split.
    - apply set_eq. intros k. rewrite !elem_of_dom. destruct (LK k) as [[-> ->]|[-> ->]]; [|done].
      rewrite <-!elem_of_dom, Hd. done.
    - intros o t S x a m E. destruct (LK o) as [[E1 E2]|[E1 _]]; [|by rewrite E1 in E].
      rewrite E1 in E. destruct (proj2 Hc _ t S x a m E) as (a' & E' & A). exists a'. by rewrite E2.
  Qed.

  Lemma hcup_hsty1 Ξ Ξ' o S : hcup Ξ Ξ' → hcup (hsty1 o S Ξ) (hsty1 o S Ξ').
  Proof.
    intros [Hd H]. split; [unfold hsty1; by rewrite !dom_alter_L, Hd|]. intros k t S1 x a m E.
    unfold hsty1 in E |- *. destruct (decide (k = o)) as [->|Nk].
    - rewrite lookup_alter_eq in E. apply fmap_Some in E as ([t0 [[S0 x0] [a0 m0]]] & L & Eq). simpl in Eq.
      injection Eq as Et ES Ex Ea Em. subst t S1 x a m. destruct (H o t0 S0 x0 a0 m0 L) as (a' & L' & A).
      exists a'. rewrite lookup_alter_eq, L'. split; [done|exact A].
    - rewrite lookup_alter_ne in E by done. destruct (H k t S1 x a m E) as (a' & L' & A).
      exists a'. by rewrite lookup_alter_ne by done.
  Qed.

  Lemma hcup_filter_key Ξ Ξ' (P : cend * hentry → Prop) `{∀ x, Decision (P x)} :
    (∀ o he he', P (o, he) ↔ P (o, he')) → hcup Ξ Ξ' → hcup (filter P Ξ) (filter P Ξ').
  Proof.
    intros HP Hc. split.
    - apply set_eq. intros o. rewrite !elem_of_dom. split.
      + intros [he' E]. apply map_lookup_filter_Some in E as [E HA]. destruct (hcup_r _ _ _ _ Hc E) as (a & E' & _).
        eexists. apply map_lookup_filter_Some. split; [exact E'|]. by rewrite (HP o _ he').
      + intros [he E]. apply map_lookup_filter_Some in E as [E HA]. destruct (hcup_l _ _ _ _ Hc E) as (a' & E' & _).
        eexists. apply map_lookup_filter_Some. split; [exact E'|]. by rewrite (HP o _ he).
    - intros o t S x a m E. apply map_lookup_filter_Some in E as [E HA].
      destruct (proj2 Hc o t S x a m E) as (a' & E' & B). exists a'. split; [|done].
      apply map_lookup_filter_Some. split; [done|]. by rewrite (HP o _ (t, (S, x, (a, m)))).
  Qed.

  Lemma hrel_cup C Ξ1 Ξ2 Ξ1' : Relation.hrel C Ξ1 Ξ2 → hcup Ξ1 Ξ1' → ∃ Ξ2', Relation.hrel C Ξ1' Ξ2' ∧ hcup Ξ2 Ξ2'.
  Proof.
    intros (R & HR & ->) Hc. eexists. split; [exists R; split; [done|reflexivity]|].
    apply hcup_filter_key; [intros; simpl; tauto|done].
  Qed.

  Lemma hcup_hforget K Ξ Ξ' : hcup Ξ Ξ' → hcup (hforget K Ξ) (hforget K Ξ').
  Proof.
    intros Hc. split; [apply dom_hforget_hfst; by rewrite (hfst_cup _ _ Hc)|].
    intros o t S x a m E. apply hforget_lookup_Some in E as ([t0 [[S0 x0] [a0 m0]]] & E0 & Hcs).
    destruct (hcup_l _ _ _ _ Hc E0) as (a' & E' & A1 & A2 & A3). simpl in *.
    destruct Hcs as [[HK Ee]|(HK & Hid & Ee)]; injection Ee as -> -> -> -> ->.
    - exists a'. rewrite (hforget_lookup_ifc K Ξ' o HK), E'. by split_and!.
    - exists a'. split; [|by split_and!]. apply hforget_lookup_Some. eexists. split; [exact E'|]. right. simpl. by split_and!.
  Qed.
End cup_facts.

Section cup_updates.
  Implicit Types (Ξ : held).

  Lemma dom_imap_some (Ξ : held) (f : cend → hentry → hentry) :
    dom (map_imap (λ o he, Some (f o he)) Ξ) = dom Ξ.
  Proof.
    apply set_eq. intros o. rewrite !elem_of_dom, map_lookup_imap. destruct (Ξ !! o); simpl; split; intros [? ?]; by eauto.
  Qed.

  Lemma flt_le a1 a a' : flt a1 a → fle a a' → flt a1 a'.
  Proof. unfold flt. intros H1 H2. by eapply fle_trans. Qed.

  Lemma hlow_cup i X Ξ Ξ1 Ξ' : hlow i X Ξ Ξ1 → hcup Ξ Ξ' → ∃ Ξ1', hlow i X Ξ' Ξ1' ∧ hcup Ξ1 Ξ1'.
  Proof.
    intros (Hd & Hk & Hdec) Hc.
    set (Ξ1' := map_imap (λ o he', Some (if decide (he'.1 = i ∧ o ∉ X ∧ ¬ idle he'.2.1.1)
                                        then default he' (Ξ1 !! o) else he')) Ξ').
    assert (∀ o, Ξ1' !! o = (λ he', if decide (he'.1 = i ∧ o ∉ X ∧ ¬ idle he'.2.1.1)
                                    then default he' (Ξ1 !! o) else he') <$> Ξ' !! o) as L1.
    { intros o. unfold Ξ1'. rewrite map_lookup_imap. by destruct (Ξ' !! o). }
    exists Ξ1'. split; [split_and!|].
    - unfold Ξ1'. by rewrite dom_imap_some.
    - intros o he' E' Hc'. rewrite L1, E'. simpl. rewrite decide_False; [done|]. intros (A & B & _).
      destruct Hc' as [Hc'|Hc']; [done|done].
    - intros o en' E' HX _. destruct (hcup_r _ _ _ _ Hc E') as (a & E & Ha & Hm & Hs). simpl in E.
      destruct (Hdec o (en'.1, (a, en'.2.2)) E HX ltac:(set_solver)) as [D1 D2]. simpl in D1, D2. split.
      + intros Hid. rewrite L1, E'. simpl. by rewrite decide_False by tauto.
      + intros Hid. destruct (D2 Hid) as (a1 & E1 & Hlt). exists a1. split; [|by eapply flt_le].
        rewrite L1, E'. simpl. rewrite decide_True by tauto. by rewrite E1.
    - split; [unfold Ξ1'; rewrite dom_imap_some, Hd; by destruct Hc|].
      intros o t S x a1 m E1. assert (o ∈ dom Ξ) as [[t0 en] E]%elem_of_dom by (rewrite <-Hd; by eapply elem_of_dom_2).
      destruct (hcup_l _ _ _ _ Hc E) as (a'' & E' & A1 & A2 & A3). simpl in E', A1, A2, A3.
      rewrite L1, E'. simpl. case_decide as Hcd.
      + rewrite E1. simpl. exists a1. split_and!; [done|apply fle_refl|done|done].
      + assert (Ξ1 !! o = Some (t0, en)) as E1'.
        { destruct (decide (t0 = i ∧ o ∉ X)) as [[-> HX]|Hn].
          - destruct (Hdec o en E HX ltac:(set_solver)) as [D1 _]. apply D1.
            destruct (decide (idle en.1.1)); [done|]. exfalso. apply Hcd. simpl. tauto.
          - apply (Hk o (t0, en) E). simpl. destruct (decide (t0 = i)) as [->|]; [|by left].
            right. destruct (decide (o ∈ X)); tauto. }
        rewrite E1 in E1'. injection E1' as <- <-. exists a''. split_and!; done.
  Qed.

  Lemma hmove_cup i j M Ξ Ξ1 Ξ' : (∀ e, e ∈ M → e ∈ dom Ξ → holds Ξ i e) → hmove i j M Ξ Ξ1 → hcup Ξ Ξ' →
    ∃ Ξ1', hmove i j M Ξ' Ξ1' ∧ hcup Ξ1 Ξ1'.
  Proof.
    intros HM (Hd & Hk & Hmv) Hc.
    set (Ξ1' := map_imap (λ o he', Some (if decide (o ∈ M) then default he' (Ξ1 !! o) else he')) Ξ').
    assert (∀ o, Ξ1' !! o = (λ he', if decide (o ∈ M) then default he' (Ξ1 !! o) else he') <$> Ξ' !! o) as L1.
    { intros o. unfold Ξ1'. rewrite map_lookup_imap. by destruct (Ξ' !! o). }
    exists Ξ1'. split; [split_and!|].
    - unfold Ξ1'. by rewrite dom_imap_some.
    - intros o he' E' Ho. rewrite L1, E'. simpl. by rewrite decide_False.
    - intros o en' Ho E'. destruct (hcup_r _ _ _ _ Hc E') as (a & E & Ha & Hm & Hs). simpl in E.
      destruct (Hmv o _ Ho E) as (a1 & E1 & H1). simpl in E1, H1. exists a1. split.
      + rewrite L1, E'. simpl. rewrite decide_True by done. by rewrite E1.
      + destruct H1 as [?|H1]; [by left|right; by eapply flt_le].
    - split; [unfold Ξ1'; rewrite dom_imap_some, Hd; by destruct Hc|].
      intros o t S x a1 m E1. assert (o ∈ dom Ξ) as [[t0 en] E]%elem_of_dom by (rewrite <-Hd; by eapply elem_of_dom_2).
      destruct (hcup_l _ _ _ _ Hc E) as (a'' & E' & A1 & A2 & A3). simpl in E', A1, A2, A3.
      rewrite L1, E'. simpl. case_decide as Ho.
      + rewrite E1. simpl. exists a1. split_and!; [done|apply fle_refl|done|done].
      + rewrite (Hk o _ E Ho) in E1. injection E1 as -> ->. simpl in E', A1, A2, A3. exists a''. split_and!; done.
  Qed.

  Lemma hlinkok_cup i o1 o2 Ξ Ξ' : hcup Ξ Ξ' → hlinkok i o1 o2 Ξ → hlinkok i o1 o2 Ξ'.
  Proof.
    intros Hc (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & Hs & L1 & L2).
    destruct (hcup_l _ _ _ _ Hc E1) as (a1' & E1' & A1 & _). destruct (hcup_l _ _ _ _ Hc E2) as (a2' & E2' & A2 & _).
    exists S1, S2, x, a1', m1, a2', m2. split_and!; [done|done|done| |].
    - eapply tlink_mono; [exact A1|done].
    - eapply tlink_mono; [exact A2|done].
  Qed.

  Lemma hopen_cup C w Ξ1 Ξ2 Ξ1' : hopen C w Ξ1 Ξ2 → hcup Ξ1 Ξ1' → ∃ Ξ2', hopen C w Ξ1' Ξ2' ∧ hcup Ξ2 Ξ2'.
  Proof.
    intros [H1 H2] Hc.
    set (Ξ2' := map_imap (λ o (he2 : hentry), Some (match Ξ1' !! o with
                  Some he1' => (he2.1, (he2.2.1, (he1'.2.2.1, he2.2.2.2))) | None => he2 end)) Ξ2).
    assert (∀ o, Ξ2' !! o = (λ he2 : hentry, match Ξ1' !! o with
                  Some he1' => (he2.1, (he2.2.1, (he1'.2.2.1, he2.2.2.2))) | None => he2 end) <$> Ξ2 !! o) as L2.
    { intros o. unfold Ξ2'. rewrite map_lookup_imap. by destruct (Ξ2 !! o). }
    exists Ξ2'. split; [split|].
    - intros o he1' E1'. destruct (hcup_r _ _ _ _ Hc E1') as (a & E1 & _).
      destruct (H1 o _ E1) as (S & E2 & HS). exists S. rewrite L2, E2, E1'. simpl. split; [|done].
      destruct he1' as [t [[S0 x0] [a0 m0]]]. done.
    - intros o he' E' Hn. assert (Ξ1 !! o = None) as Hn1.
      { destruct (Ξ1 !! o) as [he1|] eqn:F1; [|done]. destruct (hcup_l _ _ _ _ Hc F1) as (a' & F' & _). by rewrite F' in Hn. }
      rewrite L2, Hn in E'. apply fmap_Some in E' as (he2 & E2 & ->). exact (H2 o he2 E2 Hn1).
    - split; [unfold Ξ2'; by rewrite dom_imap_some|]. intros o t S x a m E2. rewrite L2, E2. simpl.
      destruct (Ξ1' !! o) as [he1'|] eqn:F1'.
      + destruct he1' as [t1 [[S1' x1] [a1' m1]]]. destruct (hcup_r _ _ _ _ Hc F1') as (a1 & E1 & B1 & B2 & B3). simpl in *.
        destruct (H1 o _ E1) as (S1 & E2' & _). rewrite E2 in E2'. simpl in E2'. injection E2' as -> _ -> -> ->.
        exists a1'. split_and!; done.
      + exists a. split_and!; [done|apply fle_refl|done|done].
  Qed.

  Lemma hlink_cup C i o1 o2 Ξ Ξ1 Ξ' : hcup Ξ Ξ' → hlink C i o1 o2 Ξ Ξ1 → ∃ Ξ1', hlink C i o1 o2 Ξ' Ξ1' ∧ hcup Ξ1 Ξ1'.
  Proof.
    intros Hc. pose proof Hc as [Hd _].
    intros [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & E1 & E2 & L1 & L2 & H1 & H2 & ->)|(Hn & H1 & H2)].
    - destruct (hcup_l _ _ _ _ Hc E1) as (a1' & E1' & A1 & _). destruct (hcup_l _ _ _ _ Hc E2) as (a2' & E2' & A2 & _).
      assert (o1 ≠ o2) as Ne by (intros <-; rewrite E1 in E2; injection E2 as _ E; by apply (pt_dual_ne x)).
      eexists. split.
      + left. exists S1, S2, x, a1', m1, a2', m2, S'. split_and!; [done|done| | |done|done|reflexivity].
        * eapply tlink_mono; [exact A1|done].
        * eapply tlink_mono; [exact A2|done].
      + apply hcup_kmapr_csub; [by apply hcup_delete, hcup_delete, hcup_hsty1|rewrite !dom_delete_L; set_solver..|done].
    - destruct (decide (ech o2 ∈ C)) as [Hc2|Hc2].
      + rewrite (H1 Hc2). eexists. split; [right; split_and!; [by rewrite Hd|intros _; reflexivity|intros A; by destruct (A Hc2)]|].
        apply hcup_filter_key; [intros; simpl; tauto|done].
      + destruct (H2 Hc2) as (t & j & S2 & x & fm & S' & fm' & E2 & Hid & Hs & ->).
        destruct (hcup_l _ _ _ _ Hc E2) as (a' & E2' & _). eexists. split.
        * right. split_and!; [by rewrite Hd|intros A; by destruct (Hc2 A)|]. intros _. exists t, j, S2, x, (a', fm.2), S', fm'.
          split_and!; [done|done|done|reflexivity].
        * by apply hcup_insert.
  Qed.

  Lemma hghost_cup K Ξ Ξ1 Ξ' : hcup Ξ Ξ' → hghost K Ξ Ξ1 → ∃ Ξ1', hghost K Ξ' Ξ1' ∧ hcup Ξ1 Ξ1'.
  Proof.
    intros Hc Hr. exact (hrel_cup _ _ _ _ Hr Hc).
  Qed.

  Lemma hsnd_cup C Mw i o Ξ Ξ1 Ξ' : hcup Ξ Ξ' → hsnd C Mw i o Ξ Ξ1 → ∃ Ξ1', hsnd C Mw i o Ξ' Ξ1' ∧ hcup Ξ1 Ξ1'.
  Proof.
    intros Hc. pose proof Hc as [Hdm _].
    intros (S0 & x & a & m & ξ & U & S & Ξo & Ξr & E1 & U1 & Hw & H1 & Hr & ->).
    destruct (hlow_cup _ _ _ _ _ H1 Hc) as (Ξo' & H1' & Hc1).
    destruct (hopen_cup _ _ _ _ _ Hr Hc1) as (Ξr' & Hr' & Hcr).
    destruct (hcup_l _ _ _ _ Hc E1) as (a1 & E1' & _).
    eexists. split; [|by apply hcup_insert, hcup_filter].
    exists S0, x, a1, m, ξ, U, S, Ξo', Ξr'. split_and!; [done|done| |done|done|done].
    intros e He. destruct (Hw e He) as [Hh|[Hn Hc0]]; [left; by apply (holds_cup Ξ)|right; by rewrite Hdm].
  Qed.

  (** The update of a discard of o, read off the held ends. *)
  Lemma hdis_cup (C : gset chan) o (Ξ Ξ1 Ξ' : held) : hcup Ξ Ξ' →
    (∃ Ξo : held, dom Ξo ⊆ {[edual o]} ∧ (ech o ∉ C → Ξo = ∅) ∧ (∀ k he, Ξo !! k = Some he → idle he.2.1.1) ∧
       Ξ1 = Ξo ∪ delete o (if decide (ech o ∈ C) then delete (edual o) Ξ else Ξ)) →
    ∃ Ξ1', (∃ Ξo : held, dom Ξo ⊆ {[edual o]} ∧ (ech o ∉ C → Ξo = ∅) ∧ (∀ k he, Ξo !! k = Some he → idle he.2.1.1) ∧
       Ξ1' = Ξo ∪ delete o (if decide (ech o ∈ C) then delete (edual o) Ξ' else Ξ')) ∧ hcup Ξ1 Ξ1'.
  Proof.
    intros Hc (Ξo & D1 & D2 & D3 & ->).
    exists (Ξo ∪ delete o (if decide (ech o ∈ C) then delete (edual o) Ξ' else Ξ')).
    split; [by exists Ξo|].
    assert (∀ Y : held, Ξo ##ₘ delete o (delete (edual o) Y)) as Hdj.
    { intros Y. apply map_disjoint_spec. intros k he he' A B. apply elem_of_dom_2, D1, elem_of_singleton in A as ->.
      rewrite lookup_delete_ne in B; [by rewrite lookup_delete_eq in B|]. apply not_eq_sym, edual_ne. }
    destruct (decide (ech o ∈ C)) as [Hin|Hin].
    - rewrite !(map_union_comm Ξo) by apply Hdj. by apply hcup_union, hcup_delete, hcup_delete.
    - rewrite (D2 Hin), !(left_id_L ∅ (∪)). by apply hcup_delete.
  Qed.

  Lemma hstep_cup C ev Ξ Ξ1 Ξ' : hcup Ξ Ξ' → hstep C ev Ξ Ξ1 → ∃ Ξ1', hstep C ev Ξ' Ξ1' ∧ hcup Ξ1 Ξ1'.
  Proof.
    intros Hc. pose proof Hc as [Hdm _]. destruct ev as [i α k|i j σ|i σ]; simpl.
    - destruct α as [| |c|v|σ|od]; [| | | |destruct σ|]; destruct k as [|j|o1 o2]; simpl;
        try (intros HH; by apply (hlow_cup _ _ _ _ _ HH Hc)); try (intros ->; exists Ξ'; split; [reflexivity|exact Hc]);
        try (intros HH; exact (hdis_cup _ _ _ _ _ Hc HH));
        try (intros (π & m1 & m2 & ->);
          eexists; split; [exists π, m1, m2; reflexivity|by apply hcup_insert, hcup_insert]).
      + intros (M & HM & ->). exists (hown M j Ξ'). split; [|by apply hcup_hown].
        exists M. split; [intros e He; by apply (holds_cup Ξ), HM|done].
      + intros Hl. by apply (hlink_cup C i o1 o2 Ξ Ξ1 Ξ').
    - destruct σ as [o w|o w|o|o b|o b|os]; simpl; try done.
      + intros (Mw & S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ξc & E1 & E2 & Hw & Ha & Hb & Hm & Ξn & Hnq & ->).
        destruct (hlow_cup _ _ _ _ _ Ha Hc) as (Ξa' & Ha' & Hca).
        destruct (hlow_cup _ _ _ _ _ Hb Hca) as (Ξb' & Hb' & Hcb).
        assert (∀ e, e ∈ Mw → e ∈ dom Ξb → holds Ξb i e) as Hwb.
        { intros e He Hed. rewrite (hlow_dom _ _ _ _ Hb), (hlow_dom _ _ _ _ Ha) in Hed.
          destruct (Hw e He) as [Hh|[Hn _]]; [|done].
          apply (hlow_holds _ _ _ _ _ _ Hb), (hlow_holds _ _ _ _ _ _ Ha), Hh. }
        destruct (hmove_cup _ _ _ _ _ _ Hwb Hm Hcb) as (Ξc' & Hm' & Hcc).
        destruct (hcup_l _ _ _ _ Hc E1) as (a1 & E1' & _). destruct (hcup_l _ _ _ _ Hc E2) as (a2 & E2' & _).
        eexists. split; [|exact (hcup_insert _ _ _ _ (hcup_insert _ _ _ _ (hcup_union _ _ Ξn Hcc)))].
        exists Mw, S0, x, a1, m, S0', x', a2, m', Ξa', Ξb', Ξc'. split_and!; try done.
        2:{ exists Ξn. split; [|done]. intros k Hk. rewrite Hdm. by apply Hnq. }
        intros e He. destruct (Hw e He) as [Hh|[Hn Hc0]]; [left; by apply (holds_cup Ξ)|right; by rewrite Hdm].
      + intros (Ξa & Ξb & H1 & H2 & Ha & Hb & ->).
        destruct (hlow_cup _ _ _ _ _ Ha Hc) as (Ξa' & Ha' & Hca).
        destruct (hlow_cup _ _ _ _ _ Hb Hca) as (Ξb' & Hb' & Hcb).
        eexists. split; [|by apply hcup_delete, hcup_delete].
        exists Ξa', Ξb'. split_and!; [by apply (holds_cup Ξ)|by apply (holds_cup Ξ)|done|done|done].
      + intros (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & E1 & E2 & Ha & Hb & ->).
        destruct (hlow_cup _ _ _ _ _ Ha Hc) as (Ξa' & Ha' & Hca).
        destruct (hlow_cup _ _ _ _ _ Hb Hca) as (Ξb' & Hb' & Hcb).
        destruct (hcup_l _ _ _ _ Hc E1) as (a1 & E1' & _). destruct (hcup_l _ _ _ _ Hc E2) as (a2 & E2' & _).
        eexists. split; [|exact (hcup_insert _ _ _ _ (hcup_insert _ _ _ _ Hcb))].
        exists S0, x, a1, m, S0', x', a2, m', Ξa', Ξb'. split_and!; done.
    - destruct σ as [o w|o w|o|o b|o b|os]; simpl; try done.
      + intros (Mw & HM). destruct (hsnd_cup _ _ _ _ _ _ _ Hc HM) as (Ξ1' & HM' & Hc1).
        exists Ξ1'. split; [by exists Mw|done].
      + intros (Ξo & H1 & H2 & ->). destruct (hlow_cup _ _ _ _ _ H2 Hc) as (Ξo' & H2' & Hc1).
        eexists. split; [|by apply hcup_delete]. exists Ξo'. split_and!; [by apply (holds_cup Ξ)|done|done].
      + intros (S0 & x & a & m & S1 & S2 & Ξo & E1 & U1 & H1 & ->).
        destruct (hlow_cup _ _ _ _ _ H1 Hc) as (Ξo' & H1' & Hc1). destruct (hcup_l _ _ _ _ Hc E1) as (a1 & E1' & _).
        eexists. split; [|by apply hcup_insert]. exists S0, x, a1, m, S1, S2, Ξo'. split_and!; done.
      + intros (S0 & x & a & m & S1 & S2 & Ξo & E1 & U1 & H1 & ->).
        destruct (hlow_cup _ _ _ _ _ H1 Hc) as (Ξo' & H1' & Hc1). destruct (hcup_l _ _ _ _ Hc E1) as (a1 & E1' & _).
        eexists. split; [|by apply hcup_insert]. exists S0, x, a1, m, S1, S2, Ξo'. split_and!; done.
      + intros (o1 & o2 & E & Hne & Hl & ->). eexists. split; [|by apply hcup_delete, hcup_delete].
        exists o1, o2. split_and!; [done|done|by apply (hlinkok_cup i o1 o2 Ξ)|done].
  Qed.

  Lemma hnext_cup C ev Ξ Ξ1 Ξ' : hcup Ξ Ξ' → hnext C ev Ξ Ξ1 → ∃ Ξ1', hnext C ev Ξ' Ξ1' ∧ hcup Ξ1 Ξ1'.
  Proof.
    intros Hc (Ξ0 & Hs & Hg). destruct (hstep_cup _ _ _ _ _ Hc Hs) as (Ξ0' & Hs' & Hc0).
    destruct (hghost_cup _ _ _ _ Hc0 Hg) as (Ξ1' & Hg' & Hc1). exists Ξ1'. split; [by exists Ξ0'|done].
  Qed.

  (** A re-choice of points, at other credits: the same points over the
      raised credits. *)
  Lemma hrepoint_cup W q Ξ0 Ξ1 Ξ0' : hcup Ξ0 Ξ0' → hrepoint W q Ξ0 Ξ1 →
    ∃ Ξ1', hrepoint W q Ξ0' Ξ1' ∧ hcup Ξ1 Ξ1'.
  Proof.
    intros [Hd Hc] Hr.
    set (Ξ1' := map_imap (λ (o : cend) (he : hentry), Some (he.1, ((he.2.1.1, hpt Ξ1 o), he.2.2))) Ξ0').
    assert (∀ o, Ξ1' !! o = (λ he : hentry, (he.1, ((he.2.1.1, hpt Ξ1 o), he.2.2))) <$> Ξ0' !! o) as L.
    { intros o. unfold Ξ1'. rewrite map_lookup_imap. by destruct (Ξ0' !! o). }
    assert (dom Ξ1' = dom Ξ0') as Hd1.
    { apply set_eq. intros o. rewrite !elem_of_dom, L. by rewrite fmap_is_Some. }
    assert (∀ o t S x a m, Ξ0 !! o = Some (t, ((S, x), (a, m))) →
      ∃ a' x1, Ξ0' !! o = Some (t, ((S, x), (a', m))) ∧ Ξ1 !! o = Some (t, ((S, x1), (a, m))) ∧
        Ξ1' !! o = Some (t, ((S, x1), (a', m))) ∧ fle a a' ∧ (fle a m.1 → fle a' m.1) ∧ (is_Some a → is_Some a') ∧
        hrepoint_at W q o (t, ((S, x), (a, m))) (t, ((S, x1), (a, m)))) as Hent.
    { intros o t S x a m E. destruct (Hc o t S x a m E) as (a' & E' & B1 & B2 & B3).
      destruct (hrepoint_some _ _ _ _ _ _ Hr E) as ([t1 [[S1 x1] [a1 m1]]] & E1 & Ha).
      pose proof Ha as (H1 & H2 & H3 & _). simpl in H1, H2, H3. injection H3 as <- <-. subst t1 S1.
      exists a', x1. split_and!; [done|done| |done|done|done|done].
      rewrite L, E'. simpl. unfold hpt. by rewrite E1. }
    exists Ξ1'. split.
    - split; [by rewrite Hd1|]. intros o he he' E E'.
      assert (o ∈ dom Ξ0) as Ho by (rewrite <-Hd; by eapply elem_of_dom_2).
      apply elem_of_dom in Ho as [[t0 [[S0 x0] [a0 m0]]] E0].
      destruct (Hent o _ _ _ _ _ E0) as (a1 & x1 & E0' & E1 & E1' & _ & _ & _ & (H1 & H2 & H3 & H4 & H5)).
      simpl in H4, H5. rewrite E0' in E. rewrite E1' in E'. simplify_eq. simpl.
      split_and!; [done|done|done|exact H4|exact H5].
    - split; [by rewrite Hd1, Hd, (hrepoint_dom _ _ _ _ Hr)|].
      intros o t S x a m E. assert (o ∈ dom Ξ0) as Ho by (rewrite <-(hrepoint_dom _ _ _ _ Hr); by eapply elem_of_dom_2).
      apply elem_of_dom in Ho as [[t0 [[S0 x0] [a0 m0]]] E0].
      destruct (Hent o _ _ _ _ _ E0) as (a1 & x1 & E0' & E1 & E1' & B1 & B2 & B3 & _).
      rewrite E1 in E. simplify_eq. exists a1. split_and!; done.
  Qed.


  Lemma hsend_out_cup C i Ξ Ξ' Ψout : hcup Ξ Ξ' → hsend_out C i Ξ Ψout → hsend_out C i Ξ' Ψout.
  Proof.
    intros Hc H. intros e en' E' He.
    destruct (hcup_r _ _ _ _ Hc E') as (a & E & Ha & _). simpl in E.
    destruct (H e _ E He) as (S1 & a1 & E1 & H0 & H1). simpl in E1, H0, H1. exists S1, a1. split_and!; [done|done|].
    destruct H1 as [?|H1]; [by left|right; by eapply flt_le].
  Qed.

  Lemma hready_cup W q Ξ Ξ' : hcup Ξ Ξ' → hready W q Ξ → hready W q Ξ'.
  Proof.
    intros Hc H s o Hw Nl e en' E' Ne Hid. destruct (hcup_r _ _ _ _ Hc E') as (a & E & _).
    rewrite (hpt_cup _ _ o Hc). exact (H s o Hw Nl e _ E Ne Hid).
  Qed.

  Lemma hview_cup Ξ Ξ' o en' : hcup Ξ Ξ' → hview Ξ' !! o = Some en' →
    ∃ a, hview Ξ !! o = Some (en'.1, (a, en'.2.2)) ∧ fle a en'.2.1 ∧ (fle a en'.2.2.1 → fle en'.2.1 en'.2.2.1) ∧
      (is_Some a → is_Some en'.2.1).
  Proof.
    intros Hc E'. unfold hview in E' |- *. rewrite lookup_fmap in E' |- *.
    destruct (Ξ' !! o) as [he'|] eqn:L; [|done]. injection E' as <-.
    destruct (hcup_r _ _ _ _ Hc L) as (a & E & A). rewrite E. by exists a.
  Qed.

  Lemma hok_cup T q Ξ Ξ' : hcup Ξ Ξ' → hok T q Ξ → hok T q Ξ'.
  Proof.
    intros Hc Hk. pose proof Hc as [Hd _]. split.
    - exact (hk_tfree Hk).
    - intros o t en' E'. destruct (hcup_r _ _ _ _ Hc E') as (a & E & _). exact (hk_thread Hk o t _ E).
    - intros o Ho Ho'. rewrite Hd in Ho' |- *. exact (hk_restr Hk o Ho Ho').
    - intros o t S x fm Ho E. destruct (hcup_r _ _ _ _ Hc E) as (a & E' & _). exact (hk_shape Hk o t S x _ Ho E').
    - intros o t t' S x S' x' fm fm' Ho E1 E2.
      destruct (hcup_r _ _ _ _ Hc E1) as (a1 & E1' & _). destruct (hcup_r _ _ _ _ Hc E2) as (a2 & E2' & _).
      exact (hk_dual Hk o t t' S x S' x' _ _ Ho E1' E2').
    - rewrite (mproj_hifc_cup _ _ _ Hc). exact (hk_ifc Hk).
    - intros o en' E'. destruct (hview_cup _ _ _ _ Hc E') as (a & E & A1 & A2 & A3).
      destruct (hk_cap Hk o _ E) as (B1 & B2 & B3). simpl in B1, B2, B3. split_and!; [by apply A3|by apply A2|done].
    - intros o en1 en2 Ho E1 E2.
      destruct (hview_cup _ _ _ _ Hc E1) as (a1 & E1' & _). destruct (hview_cup _ _ _ _ Hc E2) as (a2 & E2' & _).
      exact (hk_tsum Hk o _ _ Ho E1' E2').
    - intros s o Hw Hl. apply (holds_cup Ξ); [done|]. apply (hk_redex Hk s o Hw). by rewrite <-Hd.
    - exact (hk_fit Hk).
    - intros o t en' E' Hid. destruct (hcup_r _ _ _ _ Hc E') as (a & E & _). exact (hk_busy Hk o t _ E Hid).
  Qed.

  Lemma hview_None_cup Ξ Ξ' o : hcup Ξ Ξ' → hview Ξ' !! o = None → hview Ξ !! o = None.
  Proof.
    intros Hc L. unfold hview in L |- *. rewrite lookup_fmap in L |- *. destruct (Ξ !! o) as [he|] eqn:F; [|done].
    destruct (hcup_l _ _ _ _ Hc F) as (a' & F' & _). by rewrite F' in L.
  Qed.

  Lemma mpair_shape e en en' : en.1 = en'.1 → en.2.2 = en'.2.2 → mpair e en → mpair e en'.
  Proof. intros A B [P1 P2]. split; [by rewrite <-B|by rewrite <-A]. Qed.

  Lemma mrecv_ok_cup Ξ Ξ' o en Ψin : hcup Ξ Ξ' →
    mrecv_ok (<[o := en]> (hview Ξ)) Ψin → mrecv_ok (<[o := en]> (hview Ξ')) Ψin.
  Proof.
    intros Hc H k e1 e2 E1 E2.
    assert (∃ e0, (<[o := en]> (hview Ξ) ∪ Ψin) !! edual k = Some e0 ∧ e0.1 = e2.1 ∧ e0.2.2 = e2.2.2)
      as (e0 & E0 & S1 & S2).
    { apply lookup_union_Some_raw in E2 as [A|[A0 B]].
      - apply lookup_insert_Some in A as [[-> <-]|[Ne A]].
        + exists en. split_and!; [|done|done]. apply lookup_union_Some_raw. left. apply lookup_insert_eq.
        + destruct (hview_cup _ _ _ _ Hc A) as (a & A' & _). exists (e2.1, (a, e2.2.2)). split_and!; [|done|done].
          apply lookup_union_Some_raw. left. rewrite lookup_insert_ne by done. exact A'.
      - exists e2. split_and!; [|done|done]. apply lookup_union_Some_raw. right. split; [|done].
        apply lookup_insert_None in A0 as [A0 Ne]. apply lookup_insert_None. split; [|done].
        by apply (hview_None_cup Ξ Ξ'). }
    exact (mpairi_shape e1 e0 e1 e2 eq_refl S1 eq_refl S2 (H k e1 e0 E1 E0)).
  Qed.
End cup_updates.

(** [fpred], [hlmax] and [hpay] are defined in relation/Relation.v. *)

Section hlmax_facts.
  Implicit Types (Ξ : held).

  Lemma lookup_hlmax i X Ξ o : hlmax i X Ξ !! o =
    (λ he, if decide (he.1 = i ∧ o ∉ X ∧ ¬ idle he.2.1.1)
           then (i, (he.2.1, (fpred he.2.2.1, he.2.2.2))) else he) <$> Ξ !! o.
  Proof. unfold hlmax. rewrite map_lookup_imap. by destruct (Ξ !! o). Qed.

  Lemma flt_fpred a1 a : flt a1 a → flt (fpred a) a.
  Proof. unfold flt. destruct a1, a; simpl; lia. Qed.

  Lemma fle_fpred a1 a : flt a1 a → fle a1 (fpred a).
  Proof. unfold flt. destruct a1, a; simpl; lia. Qed.

  Lemma hpay_of_hlow i X Ξ Ξ1 : hlow i X Ξ Ξ1 → hpay i X Ξ.
  Proof.
    intros (_ & _ & Hdec) o en E Ho Hid. destruct (Hdec o en E Ho ltac:(set_solver)) as [_ D].
    destruct (D Hid) as (a1 & _ & ?). by exists a1.
  Qed.

  (** An entry of Ξ' held by j ≠ i is the entry of Ξ. *)
  Lemma hlow_other i j Y Ξ Ξ' o en : i ≠ j → hlow i Y Ξ Ξ' → Ξ' !! o = Some (j, en) → Ξ !! o = Some (j, en).
  Proof.
    intros Nij (Hd & Hk & Hdec) E.
    assert (o ∈ dom Ξ) as [[t en0] L]%elem_of_dom by (rewrite <-Hd; by eapply elem_of_dom_2).
    destruct (decide (t = i)) as [->|Nt].
    - exfalso. destruct (decide (o ∈ Y)) as [HY|HY].
      + rewrite (Hk o _ L (or_intror HY)) in E. by injection E as ->.
      + destruct (Hdec o en0 L HY ltac:(set_solver)) as [D1 D2]. destruct (decide (idle en0.1.1)) as [Hi|Hi].
        * rewrite (D1 Hi) in E. by injection E as ->.
        * destruct (D2 Hi) as (a' & E' & _). rewrite E' in E. by injection E as ->.
    - rewrite (Hk o _ L (or_introl Nt)) in E. by injection E as -> ->.
  Qed.

  Lemma hpay_hlow_other i j X Y Ξ Ξ' : i ≠ j → hpay j X Ξ → hlow i Y Ξ Ξ' → hpay j X Ξ'.
  Proof. intros Nij Hp HL o en E Ho Hid. apply (Hp o en); [by apply (hlow_other i j Y Ξ Ξ')|done|done]. Qed.

  Lemma hpay_sub i X Ξ Ξ' : Ξ' ⊆ Ξ → hpay i X Ξ → hpay i X Ξ'.
  Proof. intros Hs Hp o en E. apply Hp. by eapply lookup_weaken. Qed.

  Lemma hlmax_hlow i X Ξ : hpay i X Ξ → hlow i X Ξ (hlmax i X Ξ).
  Proof.
    intros Hp. split_and!.
    - unfold hlmax. by rewrite dom_imap_some.
    - intros o he E Hc. rewrite lookup_hlmax, E. simpl. rewrite decide_False; [done|]. intros (A & B & _).
      destruct Hc as [Hc|Hc]; done.
    - intros o en E Ho _. split.
      + intros Hid. rewrite lookup_hlmax, E. simpl. rewrite decide_False; [done|]. tauto.
      + intros Hid. destruct (Hp o en E Ho Hid) as [a1 Ha1]. exists (fpred en.2.1). split; [|by eapply flt_fpred].
        rewrite lookup_hlmax, E. simpl. by rewrite decide_True by tauto.
  Qed.

  Lemma hlmax_max i X Ξ Ξ1 : (∀ o he, Ξ !! o = Some he → is_Some he.2.2.1 ∧ fle he.2.2.1 he.2.2.2.1) →
    hlow i X Ξ Ξ1 → hcup Ξ1 (hlmax i X Ξ).
  Proof.
    intros Hcap (Hd & Hk & Hdec). split.
    - unfold hlmax. by rewrite dom_imap_some, Hd.
    - intros o t S x a1 m E1. assert (o ∈ dom Ξ) as [[t0 en] L]%elem_of_dom by (rewrite <-Hd; by eapply elem_of_dom_2).
      rewrite lookup_hlmax, L. simpl. case_decide as Hc.
      + destruct Hc as (-> & Ho & Hid). destruct en as [[S0 x0] [a0 m0]]. simpl in Hid |- *.
        destruct (Hdec o _ L Ho ltac:(set_solver)) as [_ D].
        destruct (D Hid) as (a' & E' & Hlt). simpl in E', Hlt. rewrite E' in E1. injection E1 as <- <- <- <- <-.
        destruct (Hcap o _ L) as [Hs Hc0]. simpl in Hs, Hc0.
        exists (fpred a0). split_and!; [done|by apply fle_fpred| |].
        * intros _. apply (fle_trans _ a0); [|done]. destruct a0; simpl; [lia|done].
        * intros _. destruct Hs as [k ->]. simpl. eauto.
      + assert (Ξ1 !! o = Some (t0, en)) as E1'.
        { destruct (decide (t0 = i ∧ o ∉ X)) as [[-> HX]|Hn].
          - destruct (Hdec o en L HX ltac:(set_solver)) as [D1 _]. apply D1.
            destruct (decide (idle en.1.1)); [done|]. exfalso. apply Hc. simpl. tauto.
          - apply (Hk o (t0, en) L). simpl. destruct (decide (t0 = i)) as [->|]; [|by left].
            right. destruct (decide (o ∈ X)); tauto. }
        rewrite E1 in E1'. injection E1' as <- <-. exists a1. split_and!; [done|apply fle_refl|done|done].
  Qed.

  Lemma hlmax_delete i X Ξ k : hlmax i X (delete k Ξ) = delete k (hlmax i X Ξ).
  Proof.
    apply map_eq. intros o. rewrite lookup_hlmax. destruct (decide (o = k)) as [->|Nk].
    - by rewrite !lookup_delete_eq.
    - rewrite !lookup_delete_ne by done. by rewrite lookup_hlmax.
  Qed.

  Lemma hlmax_insert_other i X Ξ k he : he.1 ≠ i → hlmax i X (<[k := he]> Ξ) = <[k := he]> (hlmax i X Ξ).
  Proof.
    intros Hne. apply map_eq. intros o. rewrite lookup_hlmax. destruct (decide (o = k)) as [->|Nk].
    - rewrite !lookup_insert_eq. simpl. rewrite decide_False; [done|]. tauto.
    - rewrite !lookup_insert_ne by done. by rewrite lookup_hlmax.
  Qed.

  Lemma hshD_hlmax h D i X Ξ : hshD h D Ξ (hlmax i X Ξ).
  Proof.
    intros o he' E _. rewrite lookup_hlmax in E. destruct (Ξ !! o) as [he|] eqn:L; [|done]. simpl in E.
    exists he. split; [done|]. case_decide; injection E as <-; done.
  Qed.

  Lemma hlmax_hforget K i X Ξ : hforget K (hlmax i X Ξ) = hlmax i X (hforget K Ξ).
  Proof.
    apply map_eq. intros o. rewrite lookup_hforget, !lookup_hlmax, lookup_hforget.
    destruct (Ξ !! o) as [[t [[S x] [a m]]]|]; simpl; [|done]. pose proof sres_live.
    repeat (case_decide; simpl); try done; naive_solver.
  Qed.

  Lemma hfst_hlmax i X Ξ : hfst (hlmax i X Ξ) = hfst Ξ.
  Proof.
    apply map_eq. intros o. rewrite !lookup_hfst, lookup_hlmax. destruct (Ξ !! o); simpl; [|done]. by case_decide.
  Qed.

  Lemma holds_hlmax i X Ξ t o : holds Ξ t o → holds (hlmax i X Ξ) t o.
  Proof.
    intros [en E]. unfold holds. rewrite lookup_hlmax, E. simpl. case_decide as Hc; [|by eexists].
    destruct Hc as [-> _]. by eexists.
  Qed.
  (** Raised credits keep raised under the exact decrement. *)
  Lemma hcup_hlmax i X Ξ Ξ' : (∀ k he, Ξ !! k = Some he → is_Some he.2.2.1 ∧ fle he.2.2.1 he.2.2.2.1) →
    hcup Ξ Ξ' → hcup (hlmax i X Ξ) (hlmax i X Ξ').
  Proof.
    intros Hcap Hc. split.
    - unfold hlmax. rewrite !dom_imap_some. by destruct Hc.
    - intros k t S x a m E. rewrite lookup_hlmax in E.
      destruct (Ξ !! k) as [[t0 [[S0 x0] [a0 m0]]]|] eqn:L; [|done]. simpl in E.
      destruct (hcup_l _ _ _ _ Hc L) as (a' & L' & A1 & A2 & A3). simpl in L', A1, A2, A3.
      destruct (Hcap k _ L) as [Hs Hle]. simpl in Hs, Hle.
      rewrite lookup_hlmax, L'. simpl. revert E.
      case_decide as Hd; intros E; injection E as <- <- <- <- <-.
      + exists (fpred a'). split_and!; [done| | |].
        * destruct a0 as [k0|], a' as [k1|]; simpl in *; try done; unfold fle in *; simpl in *; lia.
        * intros _. specialize (A2 Hle). destruct a' as [k1|], m0 as [[k2|] ?]; simpl in *; try done; unfold fle in *; simpl in *; lia.
        * destruct a0, a'; simpl in *; try done; by destruct A3.
      + exists a'. split_and!; [done|done|done|done].
  Qed.
  (** The exact decrement commutes with a renaming injective on Ξ. *)
  Lemma hlmax_gren h i X Ξ : kinj h Ξ → X ⊆ dom Ξ →
    gren h (hlmax i X Ξ) = hlmax i (set_map h X) (gren h Ξ).
  Proof.
    intros Hk HX.
    assert (kinj h (hlmax i X Ξ)) as Hk'.
    { apply (kinj_dom h Ξ); [|exact Hk]. unfold hlmax. by rewrite dom_imap_some. }
    assert (∀ o, o ∈ dom Ξ → o ∉ X ↔ h o ∉ (set_map h X : gset cend)) as Hx.
    { intros o Ho. split.
      - intros No Hy. apply elem_of_map in Hy as (u & Eu & Hu). apply No.
        apply elem_of_dom in Ho as [v1 V1]. assert (u ∈ dom Ξ) as Hud by set_solver.
        apply elem_of_dom in Hud as [v2 V2]. by rewrite (Hk o u v1 v2 V1 V2 Eu).
      - intros Ny Ho'. apply Ny. by apply elem_of_map_2. }
    apply map_eq. intros y. apply option_eq. intros v.
    rewrite (gren_lookup_iff h _ y v Hk'), lookup_hlmax. split.
    - intros (o & -> & E). rewrite lookup_hlmax in E. destruct (Ξ !! o) as [he|] eqn:L; [|done]. simpl in E.
      rewrite (gren_lookup h Ξ o he Hk L). simpl. rewrite <-E. f_equal.
      pose proof (Hx o (elem_of_dom_2 _ _ _ L)) as Hxo.
      case_decide as C1; case_decide as C2; try done; exfalso; naive_solver.
    - intros E. destruct (gren h Ξ !! y) as [he|] eqn:L; [|done]. simpl in E.
      destruct (gren_lookup_inv _ _ _ _ L) as (o & -> & Lo). exists o. split; [done|].
      rewrite lookup_hlmax, Lo. simpl. rewrite <-E. f_equal.
      pose proof (Hx o (elem_of_dom_2 _ _ _ Lo)) as Hxo.
      case_decide as C1; case_decide as C2; try done; exfalso; naive_solver.
  Qed.
End hlmax_facts.

Section cup_recv.
  Implicit Types (Ξ : held).

  Definition fmin (a b : fuel) : fuel :=
    match a, b with Some x, Some y => Some (min x y) | Some x, None => Some x | None, _ => b end.

  Lemma fmin_l a b : is_Some a → fle (fmin a b) a.
  Proof. intros [x ->]. destruct b; simpl; lia. Qed.
  Lemma fmin_r a b : fle (fmin a b) b.
  Proof. destruct a, b; simpl; lia. Qed.
  Lemma fmin_some a b : is_Some a → is_Some (fmin a b).
  Proof. intros [x ->]. destruct b; simpl; eauto. Qed.
  Lemma flt_mono_l x w a : fle x w → flt w a → flt x a.
  Proof. unfold flt. destruct x, w, a; simpl; lia. Qed.
  Lemma flt_some w a : is_Some a → flt w a → is_Some w.
  Proof. intros [k ->]. unfold flt. destruct w; simpl; [eauto|done]. Qed.
  Lemma flt_fle w a : flt w a → fle w a.
  Proof. unfold flt. destruct w, a; simpl; lia. Qed.

  Lemma hifc_cup_l C Ξ Ξ' o en : hcup Ξ Ξ' → hifc C Ξ !! o = Some en →
    ∃ a', hifc C Ξ' !! o = Some (en.1, (a', en.2.2)).
  Proof.
    intros Hc E. apply lookup_hifc_Some in E as [Hn [t E]].
    destruct (hcup_l _ _ _ _ Hc E) as (a' & E' & _). exists a'. apply lookup_hifc_Some. by eauto.
  Qed.

  Lemma hifc_cup_empty C Ξ Ξ' : hcup Ξ Ξ' → hifc C Ξ = ∅ → hifc C Ξ' = ∅.
  Proof.
    intros Hc E. apply map_eq. intros o. rewrite lookup_empty. destruct (hifc C Ξ' !! o) as [en|] eqn:F; [|done].
    exfalso. apply lookup_hifc_Some in F as [Hn [t F]]. destruct (hcup_r _ _ _ _ Hc F) as (a & F' & _).
    assert (hifc C Ξ !! o = Some (en.1, (a, en.2.2))) as G by (apply lookup_hifc_Some; eauto).
    by rewrite E, lookup_empty in G.
  Qed.

  Lemma mrecv_ok_cup_back Ξ Ξ' o en Ψin : hcup Ξ Ξ' →
    mrecv_ok (<[o := en]> (hview Ξ')) Ψin → mrecv_ok (<[o := en]> (hview Ξ)) Ψin.
  Proof.
    intros Hc H k e1 e2 E1 E2.
    assert (∃ e0, (<[o := en]> (hview Ξ') ∪ Ψin) !! edual k = Some e0 ∧ e0.1 = e2.1 ∧ e0.2.2 = e2.2.2)
      as (e0 & E0 & S1 & S2).
    { apply lookup_union_Some_raw in E2 as [A|[A0 B]].
      - apply lookup_insert_Some in A as [[-> <-]|[Ne A]].
        + exists en. split_and!; [|done|done]. apply lookup_union_Some_raw. left. apply lookup_insert_eq.
        + unfold hview in A. rewrite lookup_fmap in A. destruct (Ξ !! edual k) as [he|] eqn:F; [|done].
          injection A as <-. destruct (hcup_l _ _ _ _ Hc F) as (a' & F' & _).
          exists (he.2.1, (a', he.2.2.2)). split_and!; [|done|done].
          apply lookup_union_Some_raw. left. rewrite lookup_insert_ne by done. unfold hview. by rewrite lookup_fmap, F'.
      - exists e2. split_and!; [|done|done]. apply lookup_union_Some_raw. right. split; [|done].
        apply lookup_insert_None in A0 as [A0 Ne]. apply lookup_insert_None. split; [|done].
        unfold hview in A0 |- *. rewrite lookup_fmap in A0 |- *. destruct (Ξ !! edual k) as [he|] eqn:F; [done|].
        by rewrite (hcup_None _ _ _ Hc F). }
    exact (mpairi_shape e1 e0 e1 e2 eq_refl S1 eq_refl S2 (H k e1 e0 E1 E0)).
  Qed.

  (** An offered receive at the raised credits comes from one at the
      original credits, if the receiver can pay at those. *)
  Lemma hrecv_cup_back K i o Ψin Ξ Ξ' Ξ1' : hcup Ξ Ξ' →
    (∀ k he, Ξ !! k = Some he → is_Some he.2.2.1 ∧ fle he.2.2.1 he.2.2.2.1) →
    (∃ Ξw, hlow i {[o]} Ξ Ξw) → hrecv K i o Ψin Ξ' Ξ1' → ∃ Ξ1, hrecv K i o Ψin Ξ Ξ1 ∧ hcup Ξ1 Ξ1'.
  Proof.
    intros Hc Hcap [Ξw Hw] (S0 & x & a & m & ξ & U & S & Ξd' & E1 & U1 & HLd & EΞd & ->).
    destruct (hcup_r _ _ _ _ Hc E1) as (a0 & E0 & _). simpl in E0.
    pose proof (hpay_of_hlow _ _ _ _ Hw) as Hp.
    exists (hforget K (<[o := (i, ((S, x⁺), (m.1, m)))]> (hlmax i {[o]} Ξ) ∪ ((λ en, (i, en)) <$> Ψin))). split.
    - exists S0, x, a0, m, ξ, U, S, (hlmax i {[o]} Ξ). split_and!; [done|done|by apply hlmax_hlow|done|done].
    - apply hcup_hforget, hcup_union, hcup_insert. subst Ξd'. by apply hcup_hlmax.
  Qed.
End cup_recv.

Section cup.
  Context (κ : ctable) (N : mode).

  Theorem Pm_cup n : ∀ W Ξ Ξ' T q, hcup Ξ Ξ' → Pm κ (Some N) n W Ξ T q → Pm κ (Some N) n W Ξ' T q.
  Proof.
    induction n as [n IH] using oind. intros W Ξ Ξ' T q Hc HP.
    apply Pm_iff. intros Hn0.
    set (Φ := λ W Ξ T q, ∀ Ξ', hcup Ξ Ξ' →
      MPbody κ (Some N) n (Vm κ (Some N)) (Pm κ (Some N)) (Vm κ (Some N) n) (Pm κ (Some N) n) W Ξ' T q).
    revert Ξ' Hc. refine (Pm_ind κ (Some N) n Φ Hn0 _ W Ξ T q HP). clear W Ξ T q HP.
    intros W Ξ T q H Ξ' Hc. apply MPbody_intro. intros W1 HW1.
    destruct (Pm_body_elim _ _ _ _ _ _ _ _ _ _ _ H HW1) as (Hs & Hrd & Hh & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    simpl in Hh.
    assert (∀ c W' Ξ1 Ξ1' T' q', hcup Ξ1 Ξ1' →
      mat_cost_P n c (Pm κ (Some N)) (λ W Ξ T q, Pm κ (Some N) n W Ξ T q ∧ Φ W Ξ T q) W' Ξ1 T' q' →
      mat_cost_P n c (Pm κ (Some N)) (Pm κ (Some N) n) W' Ξ1' T' q') as Hac.
    { intros c W' Ξ1 Ξ1' T' q' Hc1 [B1 B2]. split.
      - intros Hc0. apply Pm_iff. intros _. destruct (B1 Hc0) as [_ HΦ]. exact (HΦ Ξ1' Hc1).
      - intros Hc0 j Hj. exact (IH j (oadd_lt _ _ _ Hc0 Hj) W' Ξ1 Ξ1' T' q' Hc1 (B2 Hc0 j Hj)). }
    pose proof (mproj_hifc_cup q.1 _ _ Hc) as EΣ.
    unfold MPclauses, MPsteps. split_and!.
    - intros Hirr. destruct (Hs Hirr) as (v & E & Hq & Hv & HE). exists v, E. split_and!; [done| |done].
      pose proof (Vm_tfree_nil κ (Some N) _ _ _ _ _ (hk_tfree Hh) Hv) as E0.
      rewrite (hifc_cup_empty _ _ _ Hc E0). by rewrite <-E0.
    - intros Hirr. destruct (Hrd Hirr) as [R1 R2]. split; [by rewrite EΣ|]. simpl in R2 |- *. by apply (hready_cup _ _ Ξ).
    - simpl. by apply (hok_cup _ _ Ξ).
    - intros ev q' Hst Hτ Hnd Hd. rewrite EΣ in Hd. destruct (H1 ev q' Hst Hτ Hnd Hd) as (W' & Ξ1 & HW' & Ht & A).
      cbn [htau] in Ht. destruct Ht as (Ξ0 & Ht & Hrp). destruct (hnext_cup q.1 ev Ξ Ξ0 Ξ' Hc Ht) as (Ξ0' & Ht' & Hc0).
      destruct (hrepoint_cup W' q' Ξ0 Ξ1 Ξ0' Hc0 Hrp) as (Ξ1' & Hrp' & Hc1).
      exists W', Ξ1'. split_and!; [done|by exists Ξ0'|by eapply Hac].
    - intros i o w q' Hst.
      destruct (H2 i o w q' Hst)
        as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ1 & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      cbn [cnt] in A9. destruct A9 as (B1 & B2 & B3 & B4 & B5 & B6).
      destruct (hsnd_cup _ _ _ _ Ξ Ξ1 Ξ' Hc B2) as (Ξ1' & B2' & Hc1).
      destruct (hifc_cup_l _ _ _ _ _ Hc A1) as (a' & A1').
      assert (mproj (delete o (hifc q.1 Ξ')) = mproj Ψv ∪ mproj Ψr) as Esp.
      { by rewrite mproj_delete, EΣ, <-mproj_delete, A4, mproj_union. }
      destruct (msplit (delete o (hifc q.1 Ξ')) (mproj Ψv) (mproj Ψr) (proj1 (mdisj _ _) A3) Esp)
        as (Ψv' & Ψr' & EΨ & D' & Ev & Er).
      exists S0, x, (a', fm.2), m, U, S, Ψv', Ψr', Θe, Σe, Ψout, Ξ1'. split_and!.
      + exact A1'.
      + done.
      + exact D'.
      + exact EΨ.
      + done.
      + by rewrite EΣ.
      + by rewrite Ev.
      + by rewrite (mproj_hifc_cup _ _ _ Hc1), Er.
      + split_and!; [by apply (hsend_out_cup _ _ Ξ)|exact B2'|exact B3| |intros e en He Hn Ho; apply (B5 e en He); [destruct Hc as [Hdm _]; by rewrite <-Hdm|done]
          |].
        2:{ intros e en He Hn Ho. assert (e ∉ dom Ξ) as HnX by (destruct Hc as [Hdm _]; by rewrite <-Hdm).
            destruct (B6 e en He HnX Ho) as [Ii|Tp]; [by left|right]. intros en' E.
            apply lookup_union_Some_raw in E as [E|[E0 E]].
            - destruct (hview_cup _ _ _ _ Hc1 E) as (a1 & E' & _). apply (Tp (en'.1, (a1, en'.2.2))).
              apply lookup_union_Some_raw. by left.
            - apply Tp. apply lookup_union_Some_raw. right. split; [by apply (hview_None_cup Ξ1 Ξ1')|done]. }
        intros e en en' He Hed Ho E. assert (e ∈ dom Ξ) as Hed0 by (destruct Hc as [Hdm _]; by rewrite <-Hdm).
        apply lookup_union_Some_raw in E as [E|[E0 E]].
        * destruct (hview_cup _ _ _ _ Hc1 E) as (a1 & E' & _). apply (B4 e en (en'.1, (a1, en'.2.2))); [done|done|done|].
          apply lookup_union_Some_raw. by left.
        * apply (B4 e en en'); [done|done|done|]. apply lookup_union_Some_raw. right. split; [by apply (hview_None_cup Ξ1 Ξ1')|done].
      + done.
      + by eapply Hac.
    - intros i o w q' Hst. destruct (H3 i o w q' Hst) as (S0 & x & fm & m & U & S & A1 & A2 & AX & A3).
      destruct (hifc_cup_l _ _ _ _ _ Hc A1) as (a' & A1').
      exists S0, x, (a', fm.2), m, U, S. split_and!; [exact A1'|done| |].
      { simpl in AX |- *. destruct AX as [Ξw HΞw]. destruct (hlow_cup _ _ _ _ _ HΞw Hc) as (Ξw' & ? & _). by exists Ξw'. }
      intros j Ψin Ξ1' Kr Hj Hd [-> Hok] Heq Hcnt Hw. rewrite EΣ in Hok, Heq, Hcnt |- *. cbn [cnt] in Hcnt.
      destruct Hcnt as (Hwf & Hcp & Hmr & Hrv).
      assert (∀ k he, Ξ !! k = Some he → is_Some he.2.2.1 ∧ fle he.2.2.1 he.2.2.2.1) as Hcap0.
      { intros k he E. destruct (hk_cap Hh k he.2) as (C1 & C2 & _); [unfold hview; by rewrite lookup_fmap, E|done]. }
      destruct (hrecv_cup_back _ i o Ψin Ξ Ξ' Ξ1' Hc Hcap0 AX Hrv) as (Ξ1 & Hrv1 & Hc1).
      apply (IH j (c_take_lt κ n j Hj) W1 Ξ1 Ξ1' T _ Hc1).
      apply (A3 _ Ψin); [done|done|(split; done)| | |done].
      + by rewrite (mproj_hifc_cup _ _ _ Hc1) in Heq.
      + simpl. split_and!; [done|done| |done]. by apply (mrecv_ok_cup_back Ξ Ξ').
    - intros i o q' Hst. destruct (H4 i o q' Hst) as (S0 & x & fm & Ξ1 & A1 & A2 & A3 & A4 & A5).
      cbn [cnt] in A4. destruct (hnext_cup _ _ Ξ Ξ1 Ξ' Hc A4) as (Ξ1' & A4' & Hc1).
      destruct (hifc_cup_l _ _ _ _ _ Hc A1) as (a' & A1').
      exists S0, x, (a', fm.2), Ξ1'. split_and!; [exact A1'|done|by rewrite (mproj_hifc_cup _ _ _ Hc1), EΣ|exact A4'|by eapply Hac].
    - intros i o b q' Hst. destruct (H5 i o b q' Hst) as (S0 & x & fm & S1 & S2 & Ξ1 & A1 & A2 & A3 & A4 & A5).
      cbn [cnt] in A4. destruct (hnext_cup _ _ Ξ Ξ1 Ξ' Hc A4) as (Ξ1' & A4' & Hc1).
      destruct (hifc_cup_l _ _ _ _ _ Hc A1) as (a' & A1').
      exists S0, x, (a', fm.2), S1, S2, Ξ1'. split_and!; [exact A1'|done|by rewrite (mproj_hifc_cup _ _ _ Hc1), EΣ|exact A4'|by eapply Hac].
    - intros i o b q' Hst. destruct (H6 i o b q' Hst) as (S0 & x & fm & S1 & S2 & Ξ1 & A1 & A2 & A3 & A4 & A5).
      cbn [cnt] in A4. destruct (hnext_cup _ _ Ξ Ξ1 Ξ' Hc A4) as (Ξ1' & A4' & Hc1).
      destruct (hifc_cup_l _ _ _ _ _ Hc A1) as (a' & A1').
      exists S0, x, (a', fm.2), S1, S2, Ξ1'. split_and!; [exact A1'|done|by rewrite (mproj_hifc_cup _ _ _ Hc1), EΣ|exact A4'|by eapply Hac].
    - intros i os q' Hst.
      destruct (H7 i os q' Hst) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Ξ1 & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      cbn [cnt] in A7. destruct (hnext_cup _ _ Ξ Ξ1 Ξ' Hc A7) as (Ξ1' & A7' & Hc1).
      destruct (hifc_cup_l _ _ _ _ _ Hc A3) as (a1 & A3'). destruct (hifc_cup_l _ _ _ _ _ Hc A4) as (a2 & A4').
      exists o1, o2, S1, S2, x, (a1, fm1.2), (a2, fm2.2), Ξ1'.
      split_and!; [done|done|exact A3'|exact A4'|done|by rewrite (mproj_hifc_cup _ _ _ Hc1), EΣ|exact A7'|by eapply Hac].
    - intros i o q' Hst. destruct (H8 i o q' Hst) as (A0 & Ξ1 & A1 & A2 & A3).
      cbn [cnt] in A2. destruct (hnext_cup _ _ Ξ Ξ1 Ξ' Hc A2) as (Ξ1' & A2' & Hc1).
      split.
      + destruct A0 as [A0|(S0 & x & fm & E & Hi)]; [by left|right].
        destruct (hifc_cup_l _ _ _ _ _ Hc E) as (a' & E'). by exists S0, x, (a', fm.2).
      + exists Ξ1'. split_and!; [by rewrite (mproj_hifc_cup _ _ _ Hc1), EΣ|exact A2'|by eapply Hac].
  Qed.
End cup.

Lemma mpair_choice S0 x a m S1 S2 S0' x' a' m' S1' S2' k z z' :
  mpair ((S0, x), (a, m)) ((S0', x'), (a', m')) → unfoldS S0 = SPlus S1 S2 → unfoldS S0' = SWith S1' S2' →
  mpair ((bsel k S1 S2, z), (m.1, m)) ((bsel k S1' S2', z'), (m'.1, m')).
Proof.
  intros [T Hs] U U'. split; [done|]. simpl in *.
  destruct (MRedex.ssub_unfold_with _ _ _ _ Hs U') as (A & B & UA & HA & HB).
  rewrite <-dual_unfoldS, U in UA. simpl in UA. injection UA as <- <-. by destruct k.
Qed.

Lemma mpair_msg S0 x a m ξ U S S0' x' a' m' ξ' U' S' z z' :
  mpair ((S0, x), (a, m)) ((S0', x'), (a', m')) → unfoldS S0 = SSeq (SSnd ξ U) S → unfoldS S0' = SSeq (SRcv ξ' U') S' →
  mpair ((S, z), (m.1, m)) ((S', z'), (m'.1, m')).
Proof.
  intros [T Hs] UU UU'. split; [done|]. simpl in *.
  destruct (MRedex.ssub_unfold_rcv _ _ _ _ _ Hs UU') as (A & B & UA & HA & HB).
  rewrite <-dual_unfoldS, UU in UA. simpl in UA. by injection UA as _ _ <-.
Qed.

Lemma mpair_idle en en' : mpair en en' → (idle en.1.1 ↔ idle en'.1.1).
Proof. intros [_ Hs]. rewrite <-(idle_ssub _ _ Hs). symmetry. apply idle_dual_f. Qed.

(** A hypothesis hidden from the set solvers. *)
Definition hidden (P : Prop) : Prop := P.
Lemma hide_in (P : Prop) : P → hidden P.
Proof. done. Qed.
Global Typeclasses Opaque hidden.

(** The entry of an end after the largest decrement, forgotten on K: the
    entry of an end of the same holder, point and counters whose protocol
    is the same or, on K, the restricted one. *)
Lemma hforget_hlmax_same K j X (A B : held) k t S S' y fm he' :
  A !! k = Some (t, ((S, y), fm)) → B !! k = Some (t, ((S', y), fm)) →
  (S' = S ∧ (ech k ∈ K → S = sres) ∨ ech k ∈ K ∧ S = sres) →
  hforget K (hlmax j X B) !! k = Some he' → hlmax j X A !! k = Some he'.
Proof.
  intros EA EB HS. rewrite lookup_hforget, !lookup_hlmax, EA, EB. simpl. pose proof sres_live as Hsl.
  destruct fm as [a m]. destruct (decide (ech k ∈ K)) as [HK|HK].
  - assert (S = sres) as -> by (destruct HS as [[_ HS]|[_ HS]]; [by apply HS|done]).
    simpl. repeat case_decide; intros E; simplify_eq; try done; tauto.
  - destruct HS as [[-> _]|[? _]]; [|done]. simpl. repeat case_decide; intros E; simplify_eq; try done; tauto.
Qed.

Lemma hforget_hlmax_none K j X (B : held) k t S y fm :
  B !! k = Some (t, ((S, y), fm)) → hforget K (hlmax j X B) !! k = None ↔ ech k ∈ K ∧ idle S.
Proof.
  intros EB. rewrite lookup_hforget, lookup_hlmax, EB. simpl. destruct fm as [a m]. simpl.
  repeat case_decide; simpl in *; split; intros; try done; tauto.
Qed.


Section mclauses.
  Context (κ : ctable) (cm : option mode) (n : Ix) (Hn : olt ozero n).
  Context (Xs Xt : mprel) (HL : mflow κ cm n) (HX : mfclosed κ cm Xs Xt).
  Context (HXP : ∀ W Ξ T p, Xs W Ξ T p → Pm κ cm n W Ξ T p).
  Context (W1 : world) (Ξ : held) (T : ty) (Cp Cq : gset chan) (M M' : gmap nat expr).
  Context (h : cend → cend) (D : gset chan).
  Context (Hf : qfuse h D (mproj (hifc Cp Ξ)) (Cp, M) (Cq, M')).
  Context (Hs : fside D (mproj (hifc Cp Ξ)) T (Cp, soup M)) (Hz : hfz cm h D Ξ).
  Context (HC : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) Xs W1 Ξ T (Cp, M)).
  Local Abbreviation p := (Cp, soup M).
  Local Abbreviation q := (Cq, soup M').
  Local Abbreviation Ψ := (hifc Cp Ξ).
  Local Abbreviation Σ := (mproj (hifc Cp Ξ)).
  Local Abbreviation Σq := (sdrop D (kren h (mproj (hifc Cp Ξ)))).
  Local Abbreviation Ψq := (msdrop D (mren h (hifc Cp Ξ))).
  Local Abbreviation R := (hrel h (mproj (hifc Cp Ξ)) Cp).
  Local Abbreviation Ξq := (hforget D (gren h Ξ)).

  (** The ends p holds or whose dual end p holds. *)
  Local Definition hd (o : cend) : Prop := o ∈ dom Σ ∨ edual o ∈ dom Σ ∨ ech o ∈ Cp.

  Local Lemma Hok : fuse_ok h D Σ p.
  Proof. by destruct Hf. Qed.
  Local Lemma Hd : dcomm h.
  Proof. by destruct Hok. Qed.
  Local Lemma Eq1 : Cq = set_map (gch h) Cp ∪ D.
  Proof. by destruct Hf as (_ & ? & _). Qed.
  Local Lemma Hr : mrel R M M'.
  Proof. by destruct Hf as (_ & _ & ?). Qed.
  Local Lemma HC1 : Cp ## chans_of Σ.
  Proof. apply hifc_chans. Qed.
  Local Lemma HT : tfree T.
  Proof. by destruct Hs as (_ & ? & _). Qed.
  Local Lemma Hpf : pfree Σ.
  Proof. by destruct Hs as (_ & _ & ?). Qed.
  Local Lemma HzN N : cm = Some N → hdpairs h D Ξ.
  Proof. intros ->. exact Hz. Qed.
  Local Lemma hfz_of h' D' Ξ' : (∀ N, cm = Some N → hdpairs h' D' Ξ') → hfz cm h' D' Ξ'.
  Proof. intros H. unfold hfz. destruct cm as [N|]; simpl; [by apply (H N)|done]. Qed.
  Local Lemma HokN N : cm = Some N → hok T (Cp, M) Ξ.
  Proof. intros ->. by destruct HC as (_ & _ & ? & _). Qed.

  Local Lemma hinj a b : pheld Σ p a → pheld Σ p b → h a = h b → a = b.
  Proof. destruct Hok as (_ & Hi & _). apply Hi. Qed.
  Local Lemma hpart a b : pheld Σ p a → pheld Σ p b → h b = edual (h a) → b = edual a ∨ ech (h a) ∈ D.
  Proof. destruct Hok as (_ & _ & Hp & _). apply Hp. Qed.
  Local Lemma HDc : D ## set_map (gch h) Cp.
  Proof. by destruct Hok as (_ & _ & _ & ? & _). Qed.
  Local Lemma Hdp : dpairs D (kren h Σ).
  Proof. by destruct Hok as (_ & _ & _ & _ & ?). Qed.
  Local Lemma Hk : kinj h Σ.
  Proof. apply (fuse_ok_kinj h D Σ p Hok). Qed.
  Local Lemma HkΨ : kinj h Ψ.
  Proof. apply kinj_mproj_iff, Hk. Qed.
  Local Lemma HkΞ : kinj h Ξ.
  Proof. apply (fuse_kinj_held h D (Cp, M) Ξ Hok). Qed.
  Local Lemma HDq : D ⊆ Cq.
  Proof. rewrite Eq1. apply union_subseteq_r. Qed.
  Local Lemma EΨq0 : hifc Cq Ξq = Ψq.
  Proof. rewrite hifc_hforget by apply HDq. apply (hifc_fused h D (Cp, M) Ξ Cq Hok Eq1). Qed.
  Local Lemma EΨq : mproj Ψq = Σq.
  Proof. apply mproj_fused, Hk. Qed.
  Local Lemma EΣq : mproj (hifc Cq Ξq) = Σq.
  Proof. by rewrite EΨq0, EΨq. Qed.
  Local Lemma EΣq0 : mproj (hifc Cq Ξq) = Σq.
  Proof. exact EΣq. Qed.
  Local Lemma HCs : Pshape (VNm κ cm n) W1 Σ T p.
  Proof. exact (MPclauses_shape κ cm n _ _ _ W1 Ξ T (Cp, M) HC). Qed.
  Local Lemma HCq : Cq ## chans_of Σq.
  Proof. rewrite <-EΣq. apply hifc_chans. Qed.

  (** The entries of Ψq are those of Ψ, renamed. *)
  Local Lemma lookupΨq o en : Ψ !! o = Some en → ech (h o) ∉ D → Ψq !! h o = Some en.
  Proof. intros H HD. apply msdrop_lookup. split; [|done]. apply gren_lookup; [apply HkΨ|done]. Qed.
  Local Lemma lookupΨq_inv o' en : Ψq !! o' = Some en → ∃ o, o' = h o ∧ Ψ !! o = Some en ∧ ech o' ∉ D.
  Proof.
    intros H. apply msdrop_lookup in H as [H HD]. destruct (gren_lookup_inv _ _ _ _ H) as (o & -> & Ho). eauto.
  Qed.
  Local Lemma Ψq_sub : Ψq ⊆ mren h Ψ.
  Proof. apply msdrop_sub. Qed.

  Local Lemma hd_dual o : hd o ↔ hd (edual o).
  Proof. unfold hd. rewrite edual_edual, ech_edual. tauto. Qed.

  Local Lemma hd_held o : hd o → pheld Σ p o ∨ pheld Σ p (edual o).
  Proof. unfold hd, pheld. rewrite ech_edual. tauto. Qed.

  Local Lemma hR o o' : R o o' → hd o → o' = h o.
  Proof. intros H Ho. by apply H. Qed.

  Local Lemma gch_ech o : ech (h o) = gch h (ech o).
  Proof. apply ech_gch, Hd. Qed.

  (** The restricted channels of p, renamed, are restricted in q. *)
  Local Lemma Hfwd k : ech k ∈ Cp → ech (h k) ∈ Cq.
  Proof. intros Hk1. rewrite Eq1, gch_ech. apply elem_of_union_l. by apply elem_of_map_2. Qed.

  Local Lemma notD a : ech a ∈ Cp → ech (h a) ∉ D.
  Proof.
    intros Ha HD. apply (HDc (ech (h a)) HD). rewrite gch_ech. by apply elem_of_map_2.
  Qed.

  Local Lemma hd_chan a c : hd a → c ∈ Cp → ech (h a) = gch h c → ech a = c.
  Proof. intros Ha Hc E. apply (fuse_chan h D Σ p a c Hok); [by apply hd_held|done|done]. Qed.

  Local Lemma hd_inj a b : hd a → hd b → h a = h b → a = b ∨ ech (h a) ∈ D.
  Proof.
    intros Ha Hb E. destruct (hd_held a Ha) as [A|A], (hd_held b Hb) as [B|B].
    - left. by apply hinj.
    - destruct (hpart a (edual b) A B) as [E'|E']; [by rewrite Hd, E| |by right].
      left. apply edual_inj in E'. by symmetry.
    - destruct (hpart b (edual a) B A) as [E'|E']; [by rewrite Hd, E| |right; by rewrite E].
      left. by apply edual_inj in E'.
    - left. apply edual_inj. apply hinj; [done|done|]. by rewrite !Hd, E.
  Qed.

  Local Lemma lookupq o v : Σ !! o = Some v → ech (h o) ∉ D → Σq !! h o = Some v.
  Proof. intros H HD. apply sdrop_lookup. split; [|done]. by apply kren_lookup; [apply Hk|]. Qed.

  Local Lemma lookupq_inv o' v : Σq !! o' = Some v → ∃ o, o' = h o ∧ Σ !! o = Some v ∧ ech o' ∉ D.
  Proof.
    intros H. apply sdrop_lookup in H as [H HD]. destruct (kren_lookup_inv _ _ _ _ H) as (o & -> & Ho). eauto.
  Qed.

  (** Every held end is an end p holds. *)
  Local Lemma held_hd o : o ∈ dom Ξ → hd o.
  Proof. intros Ho. destruct (held_pheld (Cp, M) Ξ o Ho) as [A|A]; unfold hd; tauto. Qed.

  Local Lemma kinjX_payload i w : (∀ e, e ∈ fends w → holds Ξ i e ∨ (e ∉ dom Ξ ∧ ech e ∈ Cp)) → kinjX h Ξ (fends w).
  Proof.
    intros Hw o x Ho Hx E. apply hinj; [by apply (held_pheld (Cp, M) Ξ)| |done].
    destruct (Hw x Hx) as [Hh|[_ Hc]]; [apply (held_pheld (Cp, M) Ξ); by eapply holds_dom|by right].
  Qed.

  Local Lemma kinjC_held : kinjC h Ξ Cp.
  Proof. intros o c Ho Hc E. apply (fuse_chan h D Σ p o c Hok); [left; by apply (held_pheld (Cp, M) Ξ)|done|done]. Qed.

  Local Lemma hR_held o o' : R o o' → o ∈ dom Ξ → o' = h o.
  Proof. intros H Ho. by apply hR, held_hd. Qed.

  Local Lemma HPh o : o ∈ dom Ξ ∨ ech o ∈ Cp → pheld Σ p o.
  Proof. intros [Ho|Ho]; [by apply (held_pheld (Cp, M) Ξ)|by right]. Qed.
  Local Lemma Hchp o c : pheld Σ p o → c ∈ Cp → ech (h o) = gch h c → ech o = c.
  Proof. intros Ho Hc E. apply (fuse_chan h D Σ p o c Hok); [by left|done|done]. Qed.
  Local Lemma HCpq c : c ∈ Cp → gch h c ∈ Cq.
  Proof. intros Hc. rewrite Eq1. apply elem_of_union_l. by apply elem_of_map_2. Qed.

  (** The ghost step of p over Cp, read on q. *)
  Local Lemma ghost_same (Y Y' : held) : dom Y ⊆ dom Ξ → hghost Cp Y Y' →
    hghost Cq (hforget D (gren h Y)) (hforget D (gren h Y')).
  Proof.
    intros HY. apply (ghost_fuse_ok h D Σ p); [exact Hok| |exact HCpq].
    intros o Ho. apply HPh. left. by apply HY.
  Qed.

  (** The two entries of every channel of q are paired: those of a
      renamed restricted channel of p by P-Held of p, those of a channel
      of D by [hfz]; no other channel has both ends held. *)
  Local Lemma hpaired_q N : cm = Some N → ∀ c, c ∈ D → hpairedP (mpairi) c (gren h Ξ).
  Proof.
    intros HN c HcD o he he' Ho F1 F2.
    destruct (gren_lookup_inv _ _ _ _ F1) as (u & -> & Hu). rewrite <-Hd in F2.
    destruct (gren_lookup_inv _ _ _ _ F2) as (u' & Eu' & Hu').
    apply (HzN N HN u u' he he'); [by rewrite Ho|by rewrite <-Eu', Hd|done|done].
  Qed.

  (** The two ends of a channel of q held: a renamed restricted channel of
      p, with the restricted pair of p, or a channel of D. *)
  Local Lemma hpair_restr u u' : u ∈ dom Ξ → u' ∈ dom Ξ → h u' = edual (h u) → ech (h u) ∉ D →
    u' = edual u ∧ ech u ∈ Cp.
  Proof.
    intros Hu Hu' Eu' HcD.
    assert (u' = edual u) as ->.
    { destruct (hd_inj u' (edual u) (held_hd u' Hu') (proj1 (hd_dual u) (held_hd u Hu))) as [?|HD']; [by rewrite Hd|done|].
      exfalso. apply HcD. rewrite <-ech_edual, <-Eu'. done. }
    split; [done|]. destruct (decide (ech u ∈ Cp)) as [|Nb]; [done|]. exfalso.
    apply (Hpf u); rewrite dom_mproj; apply dom_hifc; (split; [rewrite ?ech_edual; done|done]).
  Qed.

  Local Lemma hD_held o : ech o ∈ D → ∃ he, gren h Ξ !! o = Some he.
  Proof.
    intros HD. destruct (Hdp o HD) as (S & x & S' & K1 & _ & _).
    destruct (kren_lookup_inv _ _ _ _ K1) as (u & -> & Lu).
    apply lookup_mproj_Some in Lu as [fm Lu]. apply lookup_hifc_Some in Lu as [_ [t Lu]].
    eexists. by apply gren_lookup; [apply HkΞ|].
  Qed.

  Local Lemma htsum_q N : cm = Some N → ∀ o he he', Ξq !! o = Some he → Ξq !! edual o = Some he' →
    tpair he.2.2.2 he'.2.2.2.
  Proof.
    intros HN o he he' F1 F2. pose proof (HokN N HN) as Hk0.
    apply hforget_lookup_Some in F1 as (he0 & F1 & [[HcD ->]|(HcD & Hid & ->)]).
    2:{ apply hforget_lookup_Some in F2 as (he0' & F2 & [[HcD' _]|(_ & _ & ->)]); [by rewrite ech_edual in HcD'|].
        simpl. destruct (hpaired_q N HN (ech o) HcD o he0 he0' eq_refl F1 F2) as [[Tt _]|[I _]]; [done|done]. }
    apply hforget_lookup_Some in F2 as (he0' & F2 & [[_ ->]|(HcD' & _ & _)]); [|by rewrite ech_edual in HcD'].
    rename he0 into he. rename he0' into he'.
    destruct (gren_lookup_inv _ _ _ _ F1) as (u & -> & Hu). rewrite <-Hd in F2.
    destruct (gren_lookup_inv _ _ _ _ F2) as (u' & Eu' & Hu').
    destruct (hpair_restr u u' (elem_of_dom_2 _ _ _ Hu) (elem_of_dom_2 _ _ _ Hu') ltac:(by rewrite <-Eu', Hd) HcD)
      as [-> Hc0].
    apply (hk_tsum Hk0 u he.2 he'.2); [done|unfold hview; by rewrite lookup_fmap, Hu|unfold hview; by rewrite lookup_fmap, Hu'].
  Qed.

  (** Credits within tickets on q. *)
  Local Lemma hcap_q N : cm = Some N → ∀ o he, Ξq !! o = Some he → fle he.2.2.1 he.2.2.2.1.
  Proof.
    intros HN o he E. apply hforget_lookup_Some in E as (he0 & E & Hc).
    assert (he.2.2 = he0.2.2) as -> by (destruct Hc as [[_ ->]|(_ & _ & ->)]; done). clear Hc he. rename he0 into he.
    destruct (gren_lookup_inv _ _ _ _ E) as (u & -> & Hu).
    destruct (hk_cap (HokN N HN) u he.2) as (_ & A & _); [unfold hview; by rewrite lookup_fmap, Hu|done].
  Qed.


  (** ** τ steps of q matched by τ steps of p *)

  (** The τ clause of q, at a mode. *)
  Local Definition TAUq (ev : event) (q' : config) : Prop :=
    ∃ W' Ξ', W1 ⊑ W' ∧ htau cm W' ev (Cq, M') q' Ξq Ξ' ∧
      mat_cost_P n (ev_cost κ ev) (Pm κ cm) Xt W' Ξ' T q'.

  (** A τ step of p yields the τ step of q, through the new map h' and
      channels D'. At mode None q takes its own interface, at mode
      [Some N] the renamed held ends of p. *)
  Local Lemma tau_by (q' pc' : config) ev ev0 h' D' :
    istep (Cp, M) ev0 pc' → ev_tau ev0 → ev_cost κ ev0 = ev_cost κ ev → ¬ ev_dis ev0 → pc'.1 ## chans_of Σ →
    q'.1 ## chans_of Σq →
    fside D' Σ T (erase pc') → qfuse h' D' Σ pc' q' →
    (cm = None → senv_eqv (sdrop D' (kren h' Σ)) Σq) →
    (∀ N Ξ0 Ξp', cm = Some N → hstep Cp ev0 Ξ Ξ0 → hghost (cghost Cp ev0) Ξ0 Ξp' →
       senv_eqv (mproj (hifc pc'.1 Ξ0)) Σ ∧
       hnext Cq ev Ξq (hforget D' (gren h' Ξp')) ∧ hdpairs h' D' Ξ0 ∧ (∀ o, ech o ∈ pc'.1 → ech (h' o) ∉ D')) →
    TAUq ev q'.
  Proof.
    intros Hst Hτ Hc Hnd HC' Hq' Hs' Hf' HN HS. pose proof HC as (_ & _ & _ & H1 & _).
    destruct (H1 ev0 pc' Hst Hτ Hnd HC') as (W' & Ξp' & HW' & Hct & A). unfold TAUq. rewrite <-Hc.
    destruct cm as [N|]; simpl in Hct.
    - destruct Hct as (Ξp1 & (Ξ0 & Hs0 & Hg0) & Hrp).
      assert (cpost Cp ev0 = pc'.1) as Ecp by exact (istep_cpost_f _ _ _ Hst).
      destruct (HS N Ξ0 Ξp1 eq_refl Hs0 Hg0) as (Heq & Hnx & Hz0 & HnD).
      assert (hghost pc'.1 Ξ0 Ξp1) as Hg1 by (rewrite <-Ecp; by apply (hghost_mono (cghost Cp ev0)); [apply cghost_sub|]).
      rewrite <-(hifc_hghost pc'.1 pc'.1 Ξ0 Ξp1) in Heq by done.
      assert (hdpairs h' D' Ξp1) as Hz1.
      { apply (hdpairs_shD h' D' Ξ0); [|done]. apply (hshD_hghost h' D' pc'.1 Ξ0 Ξ0 Ξp1); [done|apply hshD_refl|done]. }
      (* The re-choice of p keeps its interface and the entries of the fused pairs. *)
      assert (senv_eqv (mproj (hifc pc'.1 Ξp')) Σ) as Heq' by (by rewrite (hrepoint_hifc _ _ _ _ Hrp)).
      assert (hdpairs h' D' Ξp') as Hz''.
      { intros o o' he he' Ho Eo E E'.
        assert (ech o ∉ pc'.1) as N1 by (intros Y; by apply (HnD o Y)).
        assert (ech o' ∉ pc'.1) as N2 by (intros Y; apply (HnD o' Y); by rewrite Eo, ech_edual).
        rewrite (hrepoint_lookup_off _ _ _ _ _ Hrp N1) in E. rewrite (hrepoint_lookup_off _ _ _ _ _ Hrp N2) in E'.
        exact (Hz1 o o' he he' Ho Eo E E'). }
      (* q re-chooses what p re-chooses when every thread of q' that waits
         on the image of a re-chosen end waits on that end in p'; otherwise
         p' is in no level of the clauses, and q keeps its points. *)
      destruct (waits_img_dec pc' q' h' Ξp1) as [J|NJ].
      + exists W', (hforget D' (gren h' Ξp')). split_and!; [done| |].
        * exists (hforget D' (gren h' Ξp1)). split; [exact Hnx|].
          apply hrepoint_forget. apply (hrepoint_gren W' pc' q' h' Ξp1 Ξp'); [done| | |exact J].
          -- pose proof (qfuse_conv _ _ _ _ _ _ Heq Hf') as Hf1. apply (fuse_kinj_held h' D' pc' Ξp1). by destruct Hf1.
          -- intros o _ Ho. pose proof Hf' as (Hok' & Eq' & _). rewrite Eq'. apply elem_of_union_l.
             rewrite (ech_gch h' o) by (by destruct Hok'). by apply elem_of_map_2.
        * eapply (at_cost_transfer κ (Some N) n Xs Xt); [done|done| | |exact Hz''|apply hcrel_refl|exact A].
          -- eapply fside_conv; [apply senv_eqv_sym, Heq'|exact Hs'].
          -- eapply qfuse_conv; [exact Heq'|exact Hf'].
      + assert (∀ j, olt ozero j → Pm κ (Some N) j W' Ξp' T pc' → False) as Hno.
        { intros j Hj HP. apply NJ. intros s o Hw _ Hc0.
          pose proof (Pm_clauses _ _ j W' Ξp' T pc' Hj HP W' (wext_refl _)) as Hcl.
          exact (waits_fused κ N j _ _ _ _ W' Ξp' T pc' q' h' D' Σ Hcl Hf' Heq' s o Hw Hc0). }
        exists W', (hforget D' (gren h' Ξp1)). split_and!; [done| |].
        * exists (hforget D' (gren h' Ξp1)). split; [exact Hnx|apply hrepoint_refl].
        * split.
          -- intros Hc0. exfalso. apply (Hno n Hn). apply HXP. exact (proj1 A Hc0).
          -- intros Hc0 j Hj. apply Pm_iff. intros Hj0. exfalso. exact (Hno j Hj0 (proj2 A Hc0 j Hj)).
    - exists W', (hlift Σq). split_and!; [done| |].
      + simpl. rewrite mproj_hifc_hlift, EΣq; [done|exact Hq'].
      + eapply (at_cost_transfer κ None n Xs Xt); [done|done|by rewrite Hct|by rewrite Hct|done| |exact A].
        simpl. rewrite mproj_hifc_hlift by exact Hq'.
        rewrite hifc_hforget by (destruct Hf' as (_ & -> & _); set_solver).
        rewrite (mproj_hifc_fused h' D' pc' Ξp' q'.1); [|by rewrite Hct; destruct Hf'|by destruct Hf' as (_ & ? & _)].
        rewrite Hct. by apply HN.
  Qed.

  (** A successor of p over the same restricted channels, against one
      of q over the same restricted channels. *)
  Local Lemma same_fuse (pc' q' : config) : pc'.1 = Cp → q'.1 = Cq → mrel R pc'.2 q'.2 →
    qfuse h D Σ pc' q' ∧ fside D Σ T (erase pc').
  Proof.
    intros E1 E2 Hm. split; [split_and!|].
    - eapply fuse_ok_proc; [|exact Hok]. simpl. by rewrite E1.
    - rewrite E2, E1. exact Eq1.
    - rewrite E1. exact Hm.
    - destruct Hs as (A & B & C). split_and!; [simpl; by rewrite E1|done|done].
  Qed.

  Local Lemma offers_beta a α : offers a α → beta_lbl α → a = ABeta ∧ α = LBeta ∨ a = AForce ∧ α = LForce.
  Proof. intros Ho [-> | ->]; destruct a; simpl in Ho; try done; auto. Qed.

  Local Lemma tau_beta i α e' f' : M' !! i = Some e' → tstep e' α f' → beta_lbl α →
    TAUq (EvSolo i α PickNone) (Cq, <[i := f']> M').
  Proof.
    intros Hi Hs' Hb. destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hc).
    destruct (thread_back R e e' α f' Hc Hs') as (a & a' & Ha & Ha' & Har & Ho').
    assert (offers a α) as Ho.
    { destruct (offers_beta a' α Ho' Hb) as [[-> ->]|[-> ->]]; destruct a; simpl in Har; done. }
    destruct (thread_fwd R e e' a α α f' Hc Ha Ho Hs') as (f & Hs0 & Hcf); [by destruct Hb as [-> | ->]|].
    destruct (same_fuse (Cp, <[i := f]> M) (Cq, <[i := f']> M')) as [Hf' Hs2]; [done|done|by apply mrel_insert; [apply Hr|]|].
    apply (tau_by _ (Cp, <[i := f]> M) _ (EvSolo i α PickNone) h D); [by eapply p_act_beta|done|done|destruct Hb as [-> | ->]; simpl; tauto|apply HC1|apply HCq
      |exact Hs2|exact Hf'|intros _; apply senv_eqv_refl|].
    intros N Ξ0 Ξp' HN Ht0 Hg0. destruct Hb as [-> | ->].
    - simpl in Ht0. subst Ξ0. split_and!; [apply senv_eqv_refl| |exact (HzN N HN)|intros o Hoc; by apply notD].
      exists Ξq. split; [done|]. by apply (ghost_same Ξ Ξp').
    - split_and!; [simpl in Ht0; rewrite (mproj_hifc_hfst_eq _ _ _ (hfst_hlow _ _ _ _ Ht0)); apply senv_eqv_refl| | |].
      + apply (hnext_fforce Cp Cq D h i Ξ Ξp' (pheld Σ p)); [exact hinj|exact HPh|apply Hd|exact Hchp|exact HCpq|apply HDc|].
        by exists Ξ0.
      + simpl in Ht0. apply (hdpairs_shD h D Ξ); [exact (hshD_hlow _ _ _ _ _ _ Ht0)|exact (HzN N HN)].
      + intros o Hoc. by apply notD.
  Qed.

  Local Lemma tau_spawn i j v' e' f' : M' !! i = Some e' → tstep e' (LSpawn v') f' → M' !! j = None →
    TAUq (EvSolo i (LSpawn v') (PickChild j)) (Cq, <[j := App v' EUnit]> (<[i := f']> M')).
  Proof.
    intros Hi Hs' Hj. destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hc).
    destruct (thread_back R e e' _ f' Hc Hs') as (a & a' & Ha & Ha' & Har & Ho').
    destruct a'; simpl in Ho'; try done. subst. destruct a as [| | |v| | | | | | |od8]; simpl in Har; try done.
    destruct (thread_fwd R e e' (ASpawn v) (LSpawn v) (LSpawn v') f' Hc Ha eq_refl Hs' I) as (f & Hs0 & Hcf).
    destruct (same_fuse (Cp, <[j := App v EUnit]> (<[i := f]> M)) (Cq, <[j := App v' EUnit]> (<[i := f']> M')))
      as [Hf' Hs2]; [done|done| |].
    { apply mrel_insert; [apply mrel_insert; [apply Hr|done]|]. auto. }
    apply (tau_by _ (Cp, <[j := App v EUnit]> (<[i := f]> M)) _ (EvSolo i (LSpawn v) (PickChild j)) h D); [|done|done|simpl; tauto|apply HC1|apply HCq
      |exact Hs2|exact Hf'|intros _; apply senv_eqv_refl|].
    - eapply p_act_spawn; [done|done|]. by apply (mrel_none R M M' j Hr).
    - intros N Ξ0 Ξp' HN Ht0 Hg0. split_and!.
      + destruct Ht0 as (A & _ & ->). simpl. rewrite (mproj_hifc_hfst_eq _ _ _ (hfst_hown _ _ _)). apply senv_eqv_refl.
      + apply (hnext_fspawn Cp Cq D h i v v' j Ξ Ξp' (pheld Σ p)); [exact hinj|exact HPh|apply Hd|exact Hchp|exact HCpq|apply HDc|].
        by exists Ξ0.
      + destruct Ht0 as (A & _ & ->). apply (hdpairs_shD h D Ξ); [apply hshD_hown|exact (HzN N HN)].
      + intros o Hoc. by apply notD.
  Qed.

  (** A creation: p creates a channel c fresh for p and Σ, and the new map
      sends its ends to those of the channel c' that q creates. *)
  Local Definition hnew (c c' : chan) (o : cend) : cend :=
    if decide (ech o = c) then cmap (λ _, c') o else h o.

  Local Lemma hnew_dcomm c c' : dcomm (hnew c c').
  Proof.
    intros o. unfold hnew. rewrite ech_edual. case_decide; [apply cmap_edual|apply Hd].
  Qed.

  Local Lemma hnew_ne c c' o : ech o ≠ c → hnew c c' o = h o.
  Proof. intros H. unfold hnew. by rewrite decide_False. Qed.

  Local Lemma hnew_ech c c' o : ech o = c → ech (hnew c c' o) = c'.
  Proof. intros H. unfold hnew. rewrite decide_True by done. by rewrite ech_cmap. Qed.

  (** The image of a held end lies on a channel of q or of Σq. *)
  Local Lemma held_img o : pheld Σ p o → ech (h o) ∈ Cq ∪ chans_of Σq.
  Proof.
    intros [Ho|Ho].
    - destruct (decide (ech (h o) ∈ D)) as [HD|HD]; [rewrite Eq1; set_solver|].
      apply elem_of_union_r. apply elem_of_dom in Ho as [v Hv]. apply elem_of_chans_of.
      apply elem_of_dom. exists v. by apply lookupq.
    - rewrite Eq1, gch_ech. apply elem_of_union_l, elem_of_union_l. by apply elem_of_map_2.
  Qed.

  Local Lemma tau_new i c' e' f' : M' !! i = Some e' →
    tstep e' (LNew c') f' → c' ∉ Cq → c' ∉ echans (soup M') →
    (Cq ∪ {[c']}) ## chans_of Σq →
    TAUq (EvSolo i (LNew c') PickNone) (Cq ∪ {[c']}, <[i := f']> M').
  Proof.
    intros Hi Hs' Hc'q Hc'E Hpre. destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hc).
    destruct (thread_back R e e' _ f' Hc Hs') as (a & a' & Ha & Ha' & Har & Ho').
    destruct a'; simpl in Ho'; try done. destruct a; simpl in Har; try done. clear Har Ho'.
    destruct (exist_fresh (Cp ∪ echans (soup M) ∪ chans_of Σ ∪ set_map ech (dom Ξ))) as [c Hcf].
    set (h' := hnew c c').
    set (R' := hrel h' Σ (Cp ∪ {[c]})).
    assert (c' ∉ chans_of Σq) as Hc'Σ by set_solver.
    assert (∀ o, pheld Σ p o → ech (h o) ≠ c') as Himg.
    { intros o Ho E. apply (held_img o) in Ho. rewrite E in Ho. set_solver. }
    assert (∀ o, o ∈ dom Σ → ech o ≠ c) as HΣc.
    { intros o Ho E. apply Hcf. apply elem_of_union_l, elem_of_union_r. rewrite <-E. by apply elem_of_chans_of. }
    assert (∀ o, o ∈ dom Ξ → ech o ≠ c) as HΞc.
    { intros o Ho E. apply Hcf. apply elem_of_union_r. rewrite <-E. by apply elem_of_map_2. }
    assert (∀ e0 o, e0 ∈ soup M → o ∈ fends e0 → ech o ≠ c) as HMc.
    { intros e0 o He0 Ho E. apply Hcf. apply elem_of_union_l, elem_of_union_l, elem_of_union_r, elem_of_echans.
      exists e0. split; [done|]. apply elem_of_fchans. eauto. }
    assert (∀ o, pheld Σ (Cp ∪ {[c]}, ∅) o ↔ pheld Σ p o ∨ ech o = c) as Hph.
    { intros o. unfold pheld. simpl. set_solver. }
    assert (∀ o, pheld Σ p o → ech o ≠ c) as Hpc.
    { intros o [Ho|Ho] E; [by apply (HΣc o)|]. apply Hcf. set_solver. }
    assert (∀ o, ech o = c → ∀ o2, pheld Σ p o2 → h' o ≠ h' o2 ∧ h' o ≠ edual (h' o2)) as Hsep.
    { intros o Ho o2 Ho2. unfold h'. rewrite (hnew_ne c c' o2) by (by apply Hpc).
      split; intros E; apply (Himg o2 Ho2).
      - rewrite <-E. by apply hnew_ech.
      - rewrite <-(ech_edual (h o2)), <-E. by apply hnew_ech. }
    assert (fuse_ok h' D Σ (Cp ∪ {[c]}, soup (<[i := e]> M))) as Hok'.
    { destruct Hok as (_ & Hi' & Hp' & HD' & Hdp'). split_and!.
      - apply hnew_dcomm.
      - intros o1 o2 H1 H2 E. apply Hph in H1, H2.
        destruct (decide (ech o1 = c)) as [E1|E1], (decide (ech o2 = c)) as [E2|E2].
        + unfold h', hnew in E. rewrite !decide_True in E by done.
          destruct o1, o2; simpl in *; congruence.
        + exfalso. destruct H2 as [H2|H2]; [|done]. by apply (proj1 (Hsep o1 E1 o2 H2)).
        + exfalso. destruct H1 as [H1|H1]; [|done]. by apply (proj1 (Hsep o2 E2 o1 H1)).
        + destruct H1 as [H1|H1]; [|done]. destruct H2 as [H2|H2]; [|done].
          unfold h' in E. rewrite !hnew_ne in E by done. by apply Hi'.
      - intros o1 o2 H1 H2 E. apply Hph in H1, H2.
        destruct (decide (ech o1 = c)) as [E1|E1], (decide (ech o2 = c)) as [E2|E2].
        + left. unfold h', hnew in E. rewrite !decide_True in E by done.
          destruct o1, o2; simpl in *; congruence.
        + exfalso. destruct H2 as [H2|H2]; [|done]. apply (proj2 (Hsep o1 E1 o2 H2)).
          by rewrite E, edual_edual.
        + exfalso. destruct H1 as [H1|H1]; [|done]. by apply (proj2 (Hsep o2 E2 o1 H1)).
        + destruct H1 as [H1|H1]; [|done]. destruct H2 as [H2|H2]; [|done].
          unfold h' in E. rewrite !hnew_ne in E by done. unfold h'. rewrite hnew_ne by done. by apply Hp'.
      - intros x Hx Hx'. simpl in Hx'. apply elem_of_map in Hx' as (y & -> & Hy).
        apply elem_of_union in Hy as [Hy|Hy].
        + apply (HD' (gch h' y) Hx).
          assert (gch h' y = gch h y) as -> by (unfold gch, h'; rewrite hnew_ne; [done|simpl; set_solver]).
          by apply elem_of_map_2.
        + apply elem_of_singleton in Hy as ->. unfold gch, h' in Hx. rewrite hnew_ech in Hx by done.
          apply Hc'q. rewrite Eq1. set_solver.
      - rewrite (kren_ext h' h Σ); [done|]. intros o Ho. unfold h'. rewrite hnew_ne; [done|]. by apply HΣc. }
    assert (set_map (gch h') (Cp ∪ {[c]}) ∪ D = Cq ∪ {[c']}) as EC.
    { rewrite set_map_union_L, set_map_singleton_L, Eq1.
      assert (gch h' c = c') as -> by (unfold gch, h'; by rewrite hnew_ech).
      assert (set_map (gch h') Cp = (set_map (gch h) Cp : gset chan)) as ->.
      { apply set_eq. intros x. rewrite !elem_of_map. split; intros (y & -> & Hy); exists y;
          (split; [|done]); unfold gch, h'; rewrite hnew_ne; try done; simpl; set_solver. }
      set_solver. }
    assert (∀ o o', (∃ e0, e0 ∈ soup M ∧ o ∈ fends e0) → R o o' → R' o o') as HRR'.
    { intros o o' (e0 & He0 & Ho) HR HO. assert (ech o ≠ c) as Hoc by (by apply (HMc e0)).
      unfold h'. rewrite hnew_ne by done. apply HR. unfold R', hrel in HO.
      revert HO. rewrite elem_of_union, elem_of_singleton. tauto. }
    assert (∃ f, tstep e (LNew c) f ∧ crel R' f f') as (f & Hs0 & Hcf').
    { apply (thread_fwd R' e e' ANew (LNew c) (LNew c') f'); [|done|done|done|].
      - apply (crel_mono R); [|done]. intros o o' Ho. apply HRR'. exists e. split; [|done].
        apply elem_of_soup. eauto.
      - split; intros _; unfold h', hnew; by rewrite decide_True. }
    assert (kren h' Σ = kren h Σ) as Ek.
    { apply kren_ext. intros o Ho. unfold h'. rewrite hnew_ne; [done|]. by apply HΣc. }
    apply (tau_by _ (Cp ∪ {[c]}, <[i := f]> M) _ (EvSolo i (LNew c) PickNone) h' D).
    - eapply p_act_new; [done|done|set_solver|set_solver].
    - done.
    - done.
    - simpl; tauto.
    - simpl. pose proof HC1. set_solver.
    - exact Hpre.
    - destruct Hs as (A & B & C). split_and!; [simpl; pose proof HC1 as HC1'; set_solver|done|done].
    - split_and!; [|done|].
      + eapply fuse_ok_proc; [|exact Hok']. done.
      + apply mrel_insert; [|done].
        apply (mrel_mono_in R R'); [|apply Hr]. intros e0 o o' (k & Hk0) Ho. apply HRR'.
        exists e0. split; [apply elem_of_soup; eauto|done].
    - intros _. rewrite Ek. apply senv_eqv_refl.
    - intros N Ξ0 Ξp' HN (π & m1 & m2 & ->) Hg0.
      assert (gren h' Ξ = gren h Ξ) as E3.
      { apply gren_ext. intros o Ho. unfold h'. rewrite hnew_ne; [done|]. by apply HΞc. }
      assert (hdpairs h' D Ξ) as HzΞ.
      { apply (hdpairs_ext h); [|exact (HzN N HN)]. intros o Ho. unfold h'. rewrite hnew_ne; [done|]. by apply HΞc. }
      assert (mproj (hifc (Cp ∪ {[c]}) Ξ) = Σ) as EΣc.
      { apply mproj_hifc_eq. intros o. simpl. rewrite !lookup_hfst.
        destruct (decide (ech o ∈ Cp ∪ {[c]})) as [Ho|Ho]; destruct (decide (ech o ∈ Cp)) as [Ho'|Ho']; try done.
        - assert (ech o = c) as Eo by set_solver. destruct (Ξ !! o) eqn:E; [|done].
          exfalso. apply (HΞc o); [by eapply elem_of_dom_2|done].
        - set_solver. }
      split_and!.
      + apply senv_eqv_of_eq. simpl. rewrite <-EΣc. apply mproj_hifc_eq. intros o. simpl. rewrite !lookup_hfst.
        case_decide as Ho; [done|].
        assert (EPos c ≠ o) as N1 by (intros <-; simpl in Ho; set_solver).
        assert (ENeg c ≠ o) as N2 by (intros <-; simpl in Ho; set_solver).
        rewrite (lookup_insert_ne _ (EPos c) o) by done. by rewrite (lookup_insert_ne _ (ENeg c) o) by done.
      + exists (hforget D (gren h' (<[EPos c := (i, ((sres, π), (m1.1, m1)))]> (<[ENeg c := (i, ((sres, π‾), (m2.1, m2)))]> Ξ)))).
        split; last first.
        { apply (ghost_fuse_ok h' D Σ (Cp ∪ {[c]}, soup (<[i := e]> M))); [exact Hok'| | |exact Hg0].
          - intros o Ho. rewrite !dom_insert_L in Ho. apply elem_of_union in Ho as [Ho|Ho].
            { apply elem_of_singleton in Ho as ->. apply Hph. by right. }
            apply elem_of_union in Ho as [Ho|Ho].
            { apply elem_of_singleton in Ho as ->. apply Hph. by right. }
            apply Hph. left. by apply (held_pheld (Cp, M) Ξ).
          - intros c0 Hc0. change (gch h' c0 ∈ Cq ∪ {[c']}). rewrite <-EC. apply elem_of_union_l. by apply elem_of_map_2. }
        exists π, m1, m2.
        assert (h' (EPos c) = EPos c') as E1 by (unfold h', hnew; by rewrite decide_True).
        assert (h' (ENeg c) = ENeg c') as E2 by (unfold h', hnew; by rewrite decide_True).
        assert (∀ o, o ∈ dom Ξ → h' o ≠ EPos c' ∧ h' o ≠ ENeg c') as Hnc.
        { intros o Ho. unfold h'. rewrite hnew_ne by (by apply HΞc).
          pose proof (Himg o (held_pheld (Cp, M) Ξ o Ho)) as Hne. split; intros E; apply Hne; by rewrite E. }
        assert (kinj h' Ξ) as K0.
        { intros o1 o2 v1 v2 H1 H2 E. apply HkΞ with v1 v2; [done|done|].
          unfold h' in E. rewrite !hnew_ne in E; [done| |]; apply HΞc; by eapply elem_of_dom_2. }
        assert (kinj h' (<[ENeg c := (i, (sres, π‾, (m2.1, m2)))]> Ξ)) as K1.
        { intros o1 o2 v1 v2 H1 H2 E. apply lookup_insert_Some in H1 as [[<- _]|[N1 H1]];
            apply lookup_insert_Some in H2 as [[<- _]|[N2 H2]]; try done.
          - exfalso. rewrite E2 in E. apply (proj2 (Hnc o2 (elem_of_dom_2 _ _ _ H2))). done.
          - exfalso. rewrite E2 in E. apply (proj2 (Hnc o1 (elem_of_dom_2 _ _ _ H1))). done.
          - by apply (K0 o1 o2 v1 v2). }
        assert (kinj h' (<[EPos c := (i, (sres, π, (m1.1, m1)))]> (<[ENeg c := (i, (sres, π‾, (m2.1, m2)))]> Ξ))) as K2.
        { intros o1 o2 v1 v2 H1 H2 E. apply lookup_insert_Some in H1 as [[<- _]|[N1 H1]];
            apply lookup_insert_Some in H2 as [[<- _]|[N2 H2]]; try done.
          - exfalso. rewrite E1 in E. apply lookup_insert_Some in H2 as [[<- _]|[_ H2]]; [by rewrite E2 in E|].
            apply (proj1 (Hnc o2 (elem_of_dom_2 _ _ _ H2))). done.
          - exfalso. rewrite E1 in E. apply lookup_insert_Some in H1 as [[<- _]|[_ H1]]; [by rewrite E2 in E|].
            apply (proj1 (Hnc o1 (elem_of_dom_2 _ _ _ H1))). done.
          - by apply (K1 o1 o2 v1 v2). }
        rewrite gren_insert by done. rewrite gren_insert by done. rewrite E1, E2, E3.
        by rewrite !hforget_insert_sres.
      + apply (hdpairs_shD h' D Ξ); [|exact HzΞ].
        assert (c' ∉ D) as Nc' by (intros Hc0; apply Hc'q; rewrite Eq1; set_solver).
        apply hshD_insert; [unfold h', hnew; rewrite decide_True by done; by rewrite ech_cmap|].
        apply hshD_insert; [unfold h', hnew; rewrite decide_True by done; by rewrite ech_cmap|].
        apply hshD_refl.
      + intros o Hoc. by apply (notD_ok h' D Σ (Cp ∪ {[c]}, soup (<[i := e]> M))).
  Qed.
  Local Lemma csub_cases' o1 o2 o : (o = edual o1 ∧ csub o1 o2 o = o2) ∨ (o = o1 ∧ csub o1 o2 o = edual o2) ∨
    (o ≠ edual o1 ∧ o ≠ o1 ∧ csub o1 o2 o = o).
  Proof.
    unfold csub. destruct (decide (o = edual o1)) as [A|A]; [by left|].
    destruct (decide (o = o1)) as [B|B]; [by right; left|by right; right].
  Qed.

  Local Lemma csub_ech y1 y2 o : ech o = ech y1 → ech (csub y1 y2 o) = ech y2.
  Proof.
    intros E. destruct (csub_cases' y1 y2 o) as [(-> & ->)|[(-> & ->)|(N1 & N2 & _)]]; [done|by rewrite ech_edual|].
    exfalso. apply ech_eq in E as [E|E]; subst; [done|]. by rewrite edual_edual in N1.
  Qed.

  Local Lemma csub_inj2 y1 y2 a b : csub y1 y2 a = csub y1 y2 b →
    a = b ∨ (ech a = ech y1 ∧ ech b = ech y2) ∨ (ech a = ech y2 ∧ ech b = ech y1).
  Proof.
    intros E.
    destruct (csub_cases' y1 y2 a) as [(Ea & Ra)|[(Ea & Ra)|(Na1 & Na2 & Ra)]];
    destruct (csub_cases' y1 y2 b) as [(Eb & Rb)|[(Eb & Rb)|(Nb1 & Nb2 & Rb)]];
    rewrite Ra, Rb in E; subst; rewrite ?ech_edual; try tauto.
    - exfalso. by apply (edual_ne y2).
    - exfalso. apply (edual_ne y2). by symmetry.
  Qed.

  Local Lemma kinj_csub2 {Y} y1 y2 (X : gmap cend Y) : ech y1 ≠ ech y2 → y2 ∉ dom X → edual y2 ∉ dom X →
    kinj (csub y1 y2) X.
  Proof.
    intros Nc N1 N2 a b va vb Ha Hb E. apply elem_of_dom_2 in Ha, Hb.
    destruct (csub_cases' y1 y2 a) as [(-> & Ra)|[(-> & Ra)|(Na1 & Na2 & Ra)]];
    destruct (csub_cases' y1 y2 b) as [(-> & Rb)|[(-> & Rb)|(Nb1 & Nb2 & Rb)]];
    rewrite Ra in E; try rewrite Rb in E; subst; try done; exfalso; try (by apply (edual_ne y2)).
  Qed.

  Local Lemma tau_link_p i e f f' y1 y2 a1 a2 b1 b2 :
    M !! i = Some e →
    tstep e (LSess (SLink ({[b1]} ∪ {[b2]}))) f → crel R f f' →
    R a1 y1 → R a2 y2 → ech b1 ∈ Cp → (b1 = a1 ∧ b2 = a2) ∨ (b1 = a2 ∧ b2 = a1) →
    ech y1 ∈ Cq → (ech y1 ∈ D → b1 = a2) →
    TAUq (EvSolo i (LSess (SLink ({[y1]} ∪ {[y2]}))) (PickLink y1 y2)) (Cq ∖ {[ech y1]}, emap (csub y1 y2) <$> <[i := f']> M').
  Proof.
    intros He Hs0 Hcf R1 R2 Hb1 Hab Hy1 HyD.
    set (h' := csub y1 y2 ∘ h).
    set (C' := Cp ∖ {[ech b1]}).
    set (D' := if decide (ech y1 ∈ D) then (D ∖ {[ech y1]}) ∪ {[ech y2]} else D).
    set (R' := hrel h' Σ C').
    pose proof HC1 as HC1'.
    assert (hd b1) as Hhb1 by (right; right; done).
    assert (∀ x, x ∈ dom Σ → ech x ≠ ech b1) as HΣb.
    { intros x Hx E. apply (HC1' (ech b1)); [done|]. rewrite <-E. by apply elem_of_chans_of. }
    assert (∀ x, (x ∈ dom Σ ∨ edual x ∈ dom Σ ∨ ech x ∈ C') → hd x) as Hhd'.
    { intros x Hx. unfold hd, C' in *. set_solver. }
    assert (∀ x, ech x = ech b1 → ¬ (x ∈ dom Σ ∨ edual x ∈ dom Σ ∨ ech x ∈ C')) as Hnb.
    { intros x Ex [Hx|[Hx|Hx]]; [by apply (HΣb x)|apply (HΣb (edual x)); [done|by rewrite ech_edual]|].
      unfold C' in Hx. set_solver. }
    (* the image of b1 *)
    assert ((b1 = a1 ∧ b2 = a2 ∧ y1 = h b1) ∨ (b1 = a2 ∧ b2 = a1 ∧ y2 = h b1)) as Hy.
    { destruct Hab as [[-> ->]|[-> ->]]; [left|right]; split_and!; try done.
      - by apply R1. - by apply R2. }
    (* no held end of p' on the channel of y1 meets one on the channel of y2 *)
    assert (∀ x, (x ∈ dom Σ ∨ ech x ∈ C') → ech (h x) = ech (h b1) → False) as Hoff.
    { intros x Hx E. apply (Hnb x).
      - apply (hd_chan x (ech b1)); [|done|by rewrite <-gch_ech]. apply Hhd'. tauto.
      - tauto. }
    assert (∀ x1 x2, (x1 ∈ dom Σ ∨ ech x1 ∈ C') → (x2 ∈ dom Σ ∨ ech x2 ∈ C') →
      ech (h x1) = ech y1 → ech (h x2) = ech y2 → False) as Hsep.
    { intros x1 x2 H1 H2 E1 E2. destruct Hy as [(_ & _ & ->)|(_ & _ & ->)]; [by apply (Hoff x1)|by apply (Hoff x2)]. }
    (* the relation after the link *)
    assert (∀ x, (x ∈ dom Σ ∨ edual x ∈ dom Σ ∨ ech x ∈ C') → ech x = ech b1 → False) as Hnb'.
    { intros x Hx E. by apply (Hnb x E). }
    assert ((b2 ∈ dom Σ ∨ edual b2 ∈ dom Σ ∨ ech b2 ∈ C') →
      csub y1 y2 (edual (h b1)) = csub y1 y2 (h b2)) as Ebase.
    { intros Hb2. assert (hd b2) as Hhb2 by (by apply Hhd').
      assert (ech b2 ≠ ech b1) as Nb by (intros E; by apply (Hnb' b2)).
      assert (h b2 ≠ h b1) as N1.
      { intros E. destruct (hd_inj b2 b1 Hhb2 Hhb1 E) as [->|HD]; [done|]. rewrite E in HD. by apply (notD b1). }
      assert (h b2 ≠ edual (h b1)) as N2.
      { intros E. rewrite <-Hd in E. destruct (hd_inj b2 (edual b1) Hhb2 (proj1 (hd_dual b1) Hhb1) E) as [->|HD].
        - apply Nb. by rewrite ech_edual.
        - rewrite E, Hd, ech_edual in HD. by apply (notD b1). }
      destruct Hy as [(<- & <- & E1)|(<- & <- & E2)].
      - assert (y2 = h b2) as Ey2 by (by apply R2). rewrite <-E1, <-Ey2.
        destruct (csub_cases' y1 y2 (edual y1)) as [(_ & ->)|[(A & _)|(A & _)]]; [|by destruct (edual_ne y1)|done].
        destruct (decide (ech y2 = ech y1)) as [E|E]; [|by rewrite csub_ne].
        apply ech_eq in E as [E|E]; [exfalso; apply N1; by rewrite <-E1, <-Ey2, E|].
        rewrite E. unfold csub. rewrite edual_edual. by rewrite decide_True.
      - assert (y1 = h b2) as Ey1 by (by apply R1). rewrite <-E2, <-Ey1.
        unfold csub at 2. rewrite decide_False by (intros HH; apply (edual_ne y1); by symmetry). rewrite decide_True by done.
        destruct (decide (ech y2 = ech y1)) as [E|E]; [|rewrite csub_ne; [done|by rewrite ech_edual]].
        exfalso. apply ech_eq in E as [E|E].
        + apply N1. by rewrite <-E2, <-Ey1.
        + apply N2. by rewrite <-E2, <-Ey1. }
    assert (∀ o o', R o o' → R' (csub b1 b2 o) (csub y1 y2 o')) as Hrel.
    { intros o o' Ho Ho'. unfold h'. simpl.
      destruct (csub_cases' b1 b2 o) as [(-> & Ro)|[(-> & Ro)|(N1 & N2 & Ro)]]; rewrite Ro in Ho' |- *.
      - rewrite (Ho (proj1 (hd_dual b1) Hhb1)), Hd. by apply Ebase.
      - rewrite (Ho Hhb1), Hd, csub_dcomm_all, <-Ebase; [by rewrite csub_dcomm_all, edual_edual|].
        revert Ho'. rewrite edual_edual, ech_edual. tauto.
      - by rewrite (Ho (Hhd' o Ho')). }
    (* the channels *)
    assert (∀ x, x ∈ Cp → gch h' x = if decide (gch h x = ech y1) then ech y2 else gch h x) as Hgch.
    { intros x Hx. unfold gch, h'. simpl. case_decide as E.
      - apply csub_ech. by rewrite gch_ech.
      - rewrite csub_ne; [done|]. by rewrite gch_ech. }
    assert (dcomm h') as Hd'.
    { intros o. unfold h'. simpl. by rewrite Hd, csub_dcomm_all. }
    assert (∀ x, x ∈ dom Σ → ech (h x) ≠ ech y1 → h' x = h x) as HΣh.
    { intros x Hx E. unfold h'. simpl. by rewrite csub_ne. }
    assert (∀ x, x ∈ dom Σ → ech (h x) = ech y1 → ech y1 ∈ D) as HΣy1.
    { intros x Hx E. destruct (decide (ech y1 ∈ D)) as [|HD]; [done|]. exfalso.
      assert (ech y1 ∈ (set_map (gch h) Cp : gset chan)) as Hg by (rewrite Eq1 in Hy1; set_solver).
      apply elem_of_map in Hg as (c & Hc & Hcp).
      pose proof (hd_chan x c (or_introl Hx) Hcp (eq_trans E Hc)) as Ex.
      apply (HC1' c Hcp). rewrite <-Ex. by apply elem_of_chans_of. }
    (* the new map on held ends *)
    assert (∀ x1 x2, (x1 ∈ dom Σ ∨ ech x1 ∈ C') → (x2 ∈ dom Σ ∨ ech x2 ∈ C') →
      csub y1 y2 (h x1) = csub y1 y2 (h x2) → h x1 = h x2) as Hcinj.
    { intros x1 x2 H1 H2 E. destruct (csub_inj2 y1 y2 _ _ E) as [?|[[E1 E2]|[E1 E2]]]; [done|..].
      - by destruct (Hsep x1 x2).
      - by destruct (Hsep x2 x1). }
    assert (∀ x, (x ∈ dom Σ ∨ ech x ∈ C') → pheld Σ p x) as Hph.
    { intros x [Hx|Hx]; [by left|right]. unfold C' in Hx. set_solver. }
    assert (∀ x1 x2, (x1 ∈ dom Σ ∨ ech x1 ∈ C') → (x2 ∈ dom Σ ∨ ech x2 ∈ C') →
      h' x1 = h' x2 → x1 = x2) as Hinj'.
    { intros x1 x2 H1 H2 E. apply hinj; [by apply Hph|by apply Hph|]. by apply Hcinj. }
    assert (kinj h' Σ) as Hk'.
    { intros x1 x2 v1 v2 H1 H2 E. apply Hinj'; [left; by eapply elem_of_dom_2|left; by eapply elem_of_dom_2|done]. }
    assert (∀ x, ech (h x) ∈ D → ech (h' x) ∈ D') as HDD'.
    { intros x Hx. unfold h', D'. simpl. case_decide as Hy1D.
      - destruct (decide (ech (h x) = ech y1)) as [E|E].
        + rewrite (csub_ech y1 y2 _ E). set_solver.
        + rewrite csub_ne by done. set_solver.
      - rewrite csub_ne; [done|]. intros E. apply Hy1D. by rewrite <-E. }
    assert (fuse_ok h' D' Σ (C', ∅)) as Hok'.
    { split_and!.
      - done.
      - intros x1 x2 H1 H2 E. by apply Hinj'.
      - intros x1 x2 H1 H2 E. unfold h' in E. simpl in E. rewrite <-csub_dcomm_all in E.
        assert (h x2 = edual (h x1)) as E'.
        { destruct (csub_inj2 y1 y2 _ _ E) as [?|[[E1 E2]|[E1 E2]]]; [done|..].
          - destruct (Hsep x2 x1); [done|done|done|by rewrite <-E2, ech_edual].
          - destruct (Hsep x1 x2); [done|done|by rewrite <-E2, ech_edual|done]. }
        destruct (hpart x1 x2 (Hph x1 H1) (Hph x2 H2) E') as [?|HD]; [by left|right]. by apply HDD'.
      - intros c Hc Hc'. simpl in Hc'. apply elem_of_map in Hc' as (x & -> & Hx). unfold C' in Hx.
        assert (x ∈ Cp) as Hxp by set_solver.
        assert (gch h x ≠ ech (h b1)) as Nx.
        { intros E. apply (Hoff (EPos x)); [by right|]. by rewrite gch_ech. }
        rewrite (Hgch x Hxp) in Hc. unfold D' in Hc. case_decide as E; case_decide as Hy1D.
        + apply (HDc (ech y1) Hy1D). rewrite <-E. by apply elem_of_map_2.
        + destruct Hy as [(_ & _ & E1)|(_ & _ & E2)].
          * apply Nx. by rewrite E, E1.
          * apply (notD b1 Hb1). by rewrite <-E2.
        + apply elem_of_union in Hc as [Hc|Hc].
          * apply (HDc (gch h x)); [set_solver|by apply elem_of_map_2].
          * apply elem_of_singleton in Hc. destruct Hy as [(_ & _ & E1)|(_ & _ & E2)].
            -- apply (notD b1 Hb1). by rewrite <-E1.
            -- apply Nx. by rewrite Hc, E2.
        + apply (HDc (gch h x)); [done|by apply elem_of_map_2].
      - intros o Ho.
        assert (∀ o0 v, Σ !! o0 = Some v → kren h' Σ !! h' o0 = Some v) as Hmv.
        { intros o0 v Hv. by apply kren_lookup. }
        assert (csub y1 y2 (edual y1) = y2) as Cs1 by (unfold csub; by rewrite decide_True).
        assert (csub y1 y2 y1 = edual y2) as Cs2.
        { unfold csub. rewrite decide_False by (intros HH; apply (edual_ne y1); by symmetry). by rewrite decide_True. }
        assert (∀ o, ech o ∈ D → ech o ≠ ech y1 →
          ∃ S x S', kren h' Σ !! o = Some (S, x) ∧ kren h' Σ !! edual o = Some (S', x‾) ∧ sdual S S') as Hother.
        { intros o1 HoD Ne. destruct (Hdp o1 HoD) as (S & x & S' & L1 & L2 & Hsd). exists S, x, S'.
          destruct (kren_lookup_inv _ _ _ _ L1) as (u & -> & Hu).
          destruct (kren_lookup_inv _ _ _ _ L2) as (w & Ew & Hw).
          split_and!; [|rewrite Ew|done].
          - rewrite <-(HΣh u) by (by eapply elem_of_dom_2 || done). by apply Hmv.
          - rewrite <-(HΣh w); [by apply Hmv|by eapply elem_of_dom_2|]. by rewrite <-Ew, ech_edual. }
        unfold D' in Ho. case_decide as Hy1D.
        + apply elem_of_union in Ho as [Ho|Ho].
          * apply Hother; set_solver.
          * apply elem_of_singleton in Ho. symmetry in Ho. apply ech_eq in Ho as [Ho|Ho].
            -- destruct (Hdp (edual y1)) as (S & x & S' & L1 & L2 & Hsd); [by rewrite ech_edual|].
               rewrite edual_edual in L2. exists S, x, S'.
               destruct (kren_lookup_inv _ _ _ _ L1) as (u & Eu & Hu).
               destruct (kren_lookup_inv _ _ _ _ L2) as (w & Ew & Hw).
               split_and!; [|subst o|done].
               ++ subst o. replace y2 with (h' u) by (unfold h'; simpl; by rewrite <-Eu). by apply Hmv.
               ++ replace (edual y2) with (h' w) by (unfold h'; simpl; by rewrite <-Ew). by apply Hmv.
            -- destruct (Hdp y1) as (S & x & S' & L1 & L2 & Hsd); [done|]. exists S, x, S'.
               destruct (kren_lookup_inv _ _ _ _ L1) as (u & Eu & Hu).
               destruct (kren_lookup_inv _ _ _ _ L2) as (w & Ew & Hw).
               split_and!; [|subst o; rewrite edual_edual|done].
               ++ subst o. replace (edual y2) with (h' u) by (unfold h'; simpl; by rewrite <-Eu). by apply Hmv.
               ++ replace y2 with (h' w) by (unfold h'; simpl; by rewrite <-Ew). by apply Hmv.
        + apply Hother; [done|]. intros E. apply Hy1D. by rewrite <-E. }
    (* the restricted channels of q' *)
    assert (set_map (gch h') C' ∪ D' = Cq ∖ {[ech y1]}) as EC.
    { rewrite Eq1. apply set_eq. intros c. split.
      - intros Hc. apply elem_of_union in Hc as [Hc|Hc].
        + apply elem_of_map in Hc as (x & -> & Hx). unfold C' in Hx.
          assert (x ∈ Cp) as Hxp by set_solver.
          assert (gch h x ≠ ech (h b1)) as Nx.
          { intros E. apply (Hoff (EPos x)); [by right|]. by rewrite gch_ech. }
          rewrite (Hgch x Hxp). case_decide as E.
          * destruct Hy as [(_ & _ & E1)|(_ & _ & E2)]; [exfalso; apply Nx; by rewrite E, E1|].
            rewrite E2, gch_ech. apply elem_of_difference. split; [apply elem_of_union_l; by apply elem_of_map_2|].
            rewrite elem_of_singleton. intros E'. apply Nx. by rewrite E, <-E', gch_ech.
          * apply elem_of_difference. split; [apply elem_of_union_l; by apply elem_of_map_2|set_solver].
        + unfold D' in Hc. case_decide as Hy1D; [|].
          * apply elem_of_union in Hc as [Hc|Hc]; [set_solver|]. apply elem_of_singleton in Hc as ->.
            destruct Hy as [(_ & _ & E1)|(_ & _ & E2)]; [exfalso; apply (notD b1 Hb1); by rewrite <-E1|].
            rewrite E2, gch_ech. apply elem_of_difference. split; [apply elem_of_union_l; by apply elem_of_map_2|].
            rewrite elem_of_singleton. intros E. apply (notD b1 Hb1). by rewrite gch_ech, E.
          * apply elem_of_difference. split; [set_solver|]. rewrite elem_of_singleton. intros ->. done.
      - intros Hc. apply elem_of_difference in Hc as [Hc Hne]. rewrite elem_of_singleton in Hne.
        apply elem_of_union in Hc as [Hc|Hc].
        + apply elem_of_map in Hc as (x & -> & Hx).
          destruct (decide (x = ech b1)) as [->|Nxb].
          * destruct Hy as [(_ & _ & E1)|(_ & _ & E2)]; [exfalso; apply Hne; by rewrite E1, gch_ech|].
            unfold D'. case_decide as Hy1D.
            -- apply elem_of_union_r, elem_of_union_r, elem_of_singleton. by rewrite E2, gch_ech.
            -- assert (ech y1 ∈ (set_map (gch h) Cp : gset chan)) as Hg by (rewrite Eq1 in Hy1; set_solver).
               apply elem_of_map in Hg as (d & Ed & Hd1).
               assert (d ≠ ech b1) as Ndb by (intros ->; apply Hne; done).
               apply elem_of_union_l, elem_of_map. exists d. split; [|unfold C'; set_solver].
               rewrite (Hgch d Hd1), decide_True by done. by rewrite E2, gch_ech.
          * apply elem_of_union_l, elem_of_map. exists x. split; [|unfold C'; set_solver].
            rewrite (Hgch x Hx), decide_False by done. done.
        + apply elem_of_union_r. unfold D'. case_decide; set_solver. }
    (* the interface *)
    assert (sdrop D' (kren h' Σ) = Σq) as EΣ.
    { apply map_eq. intros o'. apply option_eq. intros v. rewrite !sdrop_lookup. split.
      - intros [L N]. destruct (kren_lookup_inv _ _ _ _ L) as (o0 & -> & Ho0).
        assert (ech (h o0) ≠ ech y1) as Ny.
        { intros E. apply N. unfold h'. simpl. rewrite (csub_ech y1 y2 _ E). unfold D'.
          rewrite decide_True; [set_solver|]. by apply (HΣy1 o0); [eapply elem_of_dom_2|]. }
        rewrite HΣh in N |- * by (by eapply elem_of_dom_2 || done). split; [by apply kren_lookup; [apply Hk|]|].
        intros HD. apply N. unfold D'. case_decide; set_solver.
      - intros [L N]. destruct (kren_lookup_inv _ _ _ _ L) as (o0 & -> & Ho0).
        assert (ech (h o0) ≠ ech y1) as Ny.
        { intros E. destruct (decide (ech y1 ∈ D)) as [HD|HD]; [apply N; by rewrite E|].
          apply HD. by apply (HΣy1 o0); [eapply elem_of_dom_2|]. }
        rewrite <-HΣh by (by eapply elem_of_dom_2 || done). split; [by apply kren_lookup|].
        unfold D'. rewrite HΣh by (by eapply elem_of_dom_2 || done). case_decide as Hy1D; [|done].
        rewrite elem_of_union, elem_of_difference, !elem_of_singleton. intros [[? _]|E]; [done|].
        destruct Hy as [(_ & _ & E1)|(_ & _ & E2)].
        + apply (notD b1 Hb1). by rewrite <-E1.
        + apply (Hoff o0); [left; by eapply elem_of_dom_2|]. by rewrite E, E2. }
    apply (tau_by _ (C', emap (csub b1 b2) <$> <[i := f]> M) _
      (EvSolo i (LSess (SLink ({[b1]} ∪ {[b2]}))) (PickLink b1 b2)) h' D').
    - by eapply p_act_link.
    - done.
    - done.
    - simpl; tauto.
    - simpl. unfold C'. pose proof HC1' as X. set_solver.
    - simpl. pose proof HCq as X. set_solver.
    - split_and!; [simpl; unfold C'; pose proof HC1' as X; set_solver|apply HT|apply Hpf].
    - split_and!.
      + eapply fuse_ok_proc; [|exact Hok']. done.
      + simpl. by rewrite EC.
      + apply (mrel_emap2 R R'); [|apply mrel_insert; [apply Hr|done]].
        intros e0 o o' _ _ Hoo'. by apply Hrel.
    - intros _. rewrite EΣ. apply senv_eqv_refl.
    - intros N Ξ0 Ξp' HN Hl Hg0.
      enough (senv_eqv (mproj (hifc C' Ξ0)) Σ ∧
        hstep Cq (EvSolo i (LSess (SLink ({[y1]} ∪ {[y2]}))) (PickLink y1 y2)) Ξq (hforget D' (gren h' Ξ0)) ∧
        hdpairs h' D' Ξ0) as (Hga & Hgb & Hgc).
      { split_and!; [done| |done|intros o Hoc; by apply (notD_ok h' D' Σ (C', ∅))].
        exists (hforget D' (gren h' Ξ0)). split; [done|]. rewrite (hghost_empty _ _ Hg0). apply hghost_refl. }
      clear Hg0 Ξp'. rename Ξ0 into Ξp'.
      pose proof (HokN N HN) as Hk0. pose proof HkΞ as KΞ. pose proof (HzN N HN) as Hz0.
      assert (∀ u, u ∈ dom Ξ → u ∈ dom Σ ∨ ech u ∈ Cp) as Hdu.
      { intros u Hu. destruct (held_pheld (Cp, M) Ξ u Hu) as [A|A]; [by left|by right]. }
      assert (∀ u, u ∈ dom Ξ ∨ ech u ∈ Cp → hd u) as Hhdu.
      { intros u [Hu|Hu]; [by apply held_hd|by right; right]. }
      assert (∀ u, u ∈ dom Ξ → ech u ≠ ech b1 → ech (h u) ≠ ech (h b1)) as Hnu.
      { intros u Hu Nu E. apply (Hoff u); [|done]. destruct (Hdu u Hu) as [A|A]; [by left|right]. unfold C'. clear -A Nu. set_solver. }
      assert (∀ u c, u ∈ dom Ξ ∨ ech u ∈ Cp → c ∈ Cp → ech (h u) = ech (h (EPos c)) → ech u = c) as Hch.
      { intros u c Hu Hc E. by apply (hd_chan u c (Hhdu u Hu) Hc). }
      assert (∀ u v, u ∈ dom Ξ ∨ ech u ∈ Cp → v ∈ dom Ξ ∨ ech v ∈ Cp → ech v ∈ Cp →
        ech (h u) = ech (h v) → ech u = ech v) as Hch2.
      { intros u v Hu Hv Hvc E. apply (Hch u (ech v) Hu Hvc). rewrite E, (gch_ech v). done. }
      assert (∀ u, u ∈ dom Ξ ∨ ech u ∈ Cp → h u = h b1 → u = b1) as Hib1.
      { intros u Hu E. destruct (hd_inj u b1 (Hhdu u Hu) Hhb1 E) as [?|HD]; [done|]. exfalso. rewrite E in HD. by apply (notD b1). }
      assert (b1 ∈ dom Ξ ↔ edual b1 ∈ dom Ξ) as Hb1e.
      { split; [apply (hk_restr Hk0 b1 Hb1)|]. intros A. rewrite <-(edual_edual b1). apply (hk_restr Hk0 (edual b1)); [by rewrite ech_edual|done]. }
      assert (∀ u, u ∈ dom Ξ → ech u = ech b1 → ∀ he, Ξ !! u = Some he → he.2.1.1 = sres) as Hsr1.
      { intros u Hu Eu [t [[S x] fm]] E. simpl. apply (hk_shape Hk0 u t S x fm); [by rewrite Eu|done]. }
      assert (∀ u, u ∈ dom Ξ → ech (h u) = ech (h b1) → ech u = ech b1) as Hcb1.
      { intros u Hu E. by apply (Hch2 u b1 (or_introl Hu) (or_intror Hb1) Hb1). }
      (* entries of the fused held ends on the channel of b1 *)
      assert (∀ k he, gren h Ξ !! k = Some he → ech k = ech (h b1) → he.2.1.1 = sres) as Hsrq.
      { intros k he E Ek. destruct (gren_lookup_inv _ _ _ _ E) as (u & -> & Eu).
        apply (Hsr1 u (elem_of_dom_2 _ _ _ Eu)); [apply Hcb1; [by eapply elem_of_dom_2|done]|done]. }
      assert (∀ u, u ∉ dom Ξ → u ∈ dom Ξ ∨ ech u ∈ Cp → h u ∉ dom (gren h Ξ)) as Hnq.
      { intros u Nu Hu Hin. rewrite gren_dom in Hin by done. apply elem_of_map in Hin as (v & Ev & Hv).
        destruct (hd_inj u v (Hhdu u Hu) (held_hd v Hv) Ev) as [<-|HD]; [done|].
        destruct Hu as [Hu|Hu]; [done|]. by apply (notD u Hu). }
      assert (∀ k, k ∉ dom (gren h Ξ) → k ∉ dom Ξq) as Hnq'.
      { intros k Nk Hk1. apply Nk. by apply (dom_hforget D (gren h Ξ)). }
      assert (ech (h b1) ∈ Cq) as Hb1q by (by apply Hfwd).
      assert (ech (h b1) ∉ D) as Nb1D by (by apply notD).
      apply (hlink_iff4 Cp i b1 b2 Ξ Ξp' Hb1 (hk_restr Hk0)) in Hl.
      destruct Hl as [(S1 & S2 & x & ca1 & cm1 & ca2 & cm2 & S' & G1 & G2 & GL1 & GL2 & HS'1 & HS'2 & ->)
                     |[(Nb1 & Hb2C & ->)|[(Nb1 & Hb2C & t & j & S2 & x & fm & S' & fm' & G2 & Hid2 & Hss & ->)
                     |(Hb1d & Hb2C & Nb2 & ->)]]].
      + (* both held *)
        assert (b1 ∈ dom Ξ) as Hb1d by (by eapply elem_of_dom_2).
        assert (b2 ∈ dom Ξ) as Hb2d by (by eapply elem_of_dom_2).
        assert (b1 ≠ b2) as Nb12 by (intros <-; rewrite G1 in G2; injection G2 as _ E; by apply (pt_dual_ne x)).
        assert (edual b1 ∈ dom Ξ) as Hb1d' by (by apply Hb1e).
        set (Ξs := hsty1 (edual b1) S' Ξ).
        assert (dom Ξs = dom Ξ) as DΞs by (unfold Ξs, hsty1; apply dom_alter_L).
        assert (kinj h Ξs) as HkΞs by (apply (kinj_dom h Ξ); [by rewrite DΞs|apply HkΞ]).
        assert (senv_eqv (mproj (hifc C' (kmapr (csub b1 b2) (delete b1 (delete b2 Ξs))))) Σ) as Heqv.
        { apply (link_ifc_eqv T Cp M Ξ i b1 b2 S1 S2 x ca1 cm1 ca2 cm2 S'); done. }
        assert (∀ x, R x (h x)) as Rh by (intros x' _; done).
        assert (y1 = h a1) as Ey1.
        { apply R1, held_hd. destruct Hab as [[-> ->]|[-> ->]]; done. }
        assert (y2 = h a2) as Ey2.
        { apply R2, held_hd. destruct Hab as [[-> ->]|[-> ->]]; done. }
        assert (kinj h' (kmapr (csub b1 b2) (delete b1 (delete b2 Ξs)))) as Hkp.
        { apply (fuse_kinj_held h' D' (C', emap (csub b1 b2) <$> <[i := f]> M)).
          apply (fuse_ok_conv _ _ _ Σ); [exact Heqv|]. eapply fuse_ok_proc; [|exact Hok']. done. }
        assert (gren h' (kmapr (csub b1 b2) (delete b1 (delete b2 Ξs))) =
                kmapr (csub y1 y2) (delete y1 (delete y2 (gren h Ξs)))) as EG.
        { apply (link_gren h h' b1 b2 y1 y2 Ξs HkΞs); [by rewrite DΞs|by rewrite DΞs|done| |].
            -- rewrite Ey1, Ey2. destruct Hab as [[-> ->]|[-> ->]]; [done|apply (comm_L (∪))].
            -- intros o Ho N1 N2. rewrite DΞs in Ho. symmetry. apply (Hrel o (h o) (Rh o)).
               destruct (csub_cases' b1 b2 o) as [(Eo & ->)|[(Eo & _)|(Na & Nb & ->)]].
               ++ destruct (held_pheld (Cp, M) Ξ b2 Hb2d) as [A|A]; [by left|right; right].
                  unfold C'. apply elem_of_difference. split; [done|]. rewrite elem_of_singleton.
                  intros E. apply ech_eq in E as [E|E]; [done|]. apply N2. by rewrite Eo, E, edual_edual.
               ++ done.
               ++ destruct (held_pheld (Cp, M) Ξ o Ho) as [A|A]; [by left|right; right].
                  unfold C'. apply elem_of_difference. split; [done|]. rewrite elem_of_singleton.
                  intros E. apply ech_eq in E as [E|E]; [apply Nb; by rewrite E|apply Na; by rewrite E, edual_edual]. }
        assert (gren h Ξs = hsty1 (edual (h b1)) S' (gren h Ξ)) as EGs.
        { unfold Ξs. rewrite hsty1_gren, Hd; [done|apply HkΞ|done]. }
        apply elem_of_dom in Hb1d' as [heb Heb].
        assert (gren h Ξ !! edual (h b1) = Some heb) as Feb by (rewrite <-Hd; by apply gren_lookup; [apply HkΞ|]).
        assert (heb.2.1.1 = sres) as Hebs by (apply (Hsr1 (edual b1)); [by eapply elem_of_dom_2|by rewrite ech_edual|done]).
        assert (S1 = sres) as ES1 by (apply (hk_shape Hk0 b1 i S1 x (ca1, cm1)); done).
        assert (gren h Ξ !! h b1 = Some (i, ((S1, x), (ca1, cm1)))) as Fb1 by (by apply gren_lookup).
        assert (gren h Ξ !! h b2 = Some (i, ((S2, x‾), (ca2, cm2)))) as Fb2 by (by apply gren_lookup).
        assert (tpair cm1 heb.2.2.2) as Tp.
        { apply (hk_tsum Hk0 b1 ((S1, x), (ca1, cm1)) heb.2); [done|by rewrite lookup_hview, G1|by rewrite lookup_hview, Heb]. }
        assert (tcap ca1 cm1 ∧ tcap ca2 cm2) as [C1 C2].
        { split; [destruct (hk_cap Hk0 b1 ((S1, x), (ca1, cm1))) as (_ & ? & ?); [by rewrite lookup_hview, G1|by split]|].
          destruct (hk_cap Hk0 b2 ((S2, x‾), (ca2, cm2))) as (_ & ? & ?); [by rewrite lookup_hview, G2|by split]. }
        assert (ech (h b2) ∈ D → ech b2 ∉ Cp) as HDb2 by (intros HD Hp; by apply (notD b2 Hp)).
        assert (ech (h b2) ∉ Cq → ech b2 ∉ Cp) as HCb2 by (intros HD Hp; by apply HD, Hfwd).
        assert (ech (h b2) ∈ Cq → ech (h b2) ∉ D → ech b2 ∈ Cp) as HCb2'.
        { intros Hq ND. rewrite Eq1 in Hq. apply elem_of_union in Hq as [Hq|Hq]; [|done].
          apply elem_of_map in Hq as (c & Ec & Hc). by rewrite (Hch b2 c (or_introl Hb2d) Hc Ec). }
        (* the pair of the fused partner of b2, when b2 is fused *)
        assert (ech (h b2) ∈ D → ∃ heq, gren h Ξ !! edual (h b2) = Some heq ∧ mpairi (S2, x‾, (ca2, cm2)) heq.2) as Hpr2.
        { intros HD. destruct (hD_held (edual (h b2))) as [heq Feq]; [by rewrite ech_edual|].
          exists heq. split; [done|]. exact (hpaired_q N HN (ech (h b2)) HD (h b2) _ heq eq_refl Fb2 Feq). }
        split_and!; [exact Heqv| |].
        * (* q's link *)
          destruct Hy as [(Eb1 & Eb2 & Ey)|(Eb1 & Eb2 & Ey)].
          -- (* y1 the image of b1 *)
             assert (y2 = h b2) as Ey' by (by rewrite Ey2, <-Eb2).
             assert (D' = D) as ED' by (unfold D'; rewrite decide_False; [done|by rewrite Ey]).
             rewrite ED', EG, EGs, <-Ey. rewrite <-Ey in Fb1, Feb. rewrite <-Ey' in Fb2.
             set (D'' := if decide (ech y2 ∈ D) then D ∪ {[ech y1]} else D).
             assert (ech y1 ∉ D) as Ny1D by (by rewrite Ey).
             set (Z := delete y1 (delete y2 (hsty1 (edual y1) S' (gren h Ξ)))).
             assert (hforget D (kmapr (csub y1 y2) Z) = kmapr (csub y1 y2) (hforget D'' Z)) as EZ.
             { change (kmapr (csub y1 y2) Z) with (gren (csub y1 y2) Z).
               change (kmapr (csub y1 y2) (hforget D'' Z)) with (gren (csub y1 y2) (hforget D'' Z)).
               apply gren_hforget; [apply kinj_csub; unfold Z; rewrite !dom_delete_L; clear -y1; set_solver|].
               intros o Ho. unfold Z in Ho. rewrite !dom_delete_L in Ho.
               destruct (csub_cases' y1 y2 o) as [(-> & ->)|[(-> & _)|(Na & Nb & ->)]]; [|clear -Ho; set_solver|].
               - rewrite ech_edual. unfold D''. case_decide as Hd2; clear -Hd2 Ny1D; set_solver.
               - assert (ech o ≠ ech y1) as Ne.
                 { intros E. apply ech_eq in E as [E|E]; [done|]. apply Na. by rewrite E, edual_edual. }
                 unfold D''. case_decide; clear -Ne; set_solver. }
             rewrite EZ. unfold Z. rewrite !hforget_delete.
             destruct (decide (ech y2 ∈ D)) as [Hy2D|Ny2D].
             ++ assert (D'' = D ∪ {[ech y1]}) as ED'' by (unfold D''; first [reflexivity|by case_decide]).
                rewrite ED''. destruct (Hpr2 ltac:(by rewrite <-Ey')) as (heq & Feq & Pq).
                rewrite <-Ey' in Feq.
                assert (ssub S2 S') as Hs2 by (apply HS'1, HDb2; by rewrite <-Ey').
                assert (hforget (D ∪ {[ech y1]}) (gren h Ξ) = Ξq) as EF.
                { apply hforget_add_sres. intros o he E Eo. apply (Hsrq o he E). by rewrite Eo, Ey. }
                destruct (decide (idle S2)) as [Hi2|Hi2].
                ** (* b2 idle: q releases the channel of y1 *)
                   rewrite hforget_hsty1_idle by (first [rewrite ech_edual; apply elem_of_union_r, elem_of_singleton; done|by apply (idle_ssub _ _ Hs2)]).
                   rewrite EF. apply hlink_rel2.
                   --- apply (elem_of_dom_2 _ _ (i, ((sres, x), (ca1, cm1)))). rewrite hforget_lookup_ifc by done.
                       by rewrite <-ES1.
                   --- by apply HDq.
                   --- intros Hin. apply elem_of_dom in Hin as [he' E']. apply hforget_lookup_Some in E' as (he0 & E0 & [[HK _]|(_ & Hnn & _)]); [done|].
                       rewrite Fb2 in E0. injection E0 as <-. by apply Hnn.
                   --- intros Hin. apply elem_of_dom in Hin as [he' E']. apply hforget_lookup_Some in E' as (he0 & E0 & [[HK _]|(_ & Hnn & _)]); [by rewrite ech_edual in HK|].
                       rewrite Feq in E0. injection E0 as <-. apply Hnn.
                       destruct Pq as [[_ Hsq]|[_ I]]; [|done]. simpl in Hsq. rewrite <-(idle_ssub _ _ Hsq). by apply idle_dual_f.
                   --- rewrite filter_ech_delete, kmapr_csub_id.
                       { apply map_eq. intros k. destruct (decide (k = y1)) as [->|N1]; [by rewrite !lookup_delete_eq|].
                         repeat rewrite (lookup_delete_ne _ y1 k) by done.
                         destruct (decide (k = y2)) as [->|N2].
                         - rewrite lookup_delete_eq. symmetry.
                           rewrite (lookup_delete_ne Ξq (edual y1) y2); [|intros E; apply Ny1D; rewrite <-ech_edual, E; done].
                           apply hforget_lookup_None. right. eexists. split; [exact Fb2|]. split; [done|done].
                         - by rewrite (lookup_delete_ne _ y2 k) by done. }
                       intros k Hk1. rewrite !dom_delete_L in Hk1. intros E. apply ech_eq in E as [E|E]; rewrite E, !elem_of_difference, !elem_of_singleton, ?edual_edual in Hk1; destruct Hk1 as [[[_ HA1] HB1] HC1]; first [by apply HA1|by apply HC1].
                ** (* b2 live: q links two held ends *)
                   assert (¬ idle S') as HiS' by (by rewrite <-(idle_ssub _ _ Hs2)).
                   rewrite hforget_hsty1_live; [|rewrite ech_edual; apply elem_of_union_r, elem_of_singleton; done|done|].
                   2:{ intros he E. rewrite Feb in E. injection E as <-. rewrite Hebs. apply sres_live. }
                   rewrite EF. left. exists sres, sres, x, ca1, cm1, ca2, cm2, sres. split_and!.
                   --- rewrite hforget_lookup_ifc by done. by rewrite <-ES1.
                   --- apply hforget_lookup_Some. eexists. split; [exact Fb2|]. right. simpl. by split_and!.
                   --- done.
                   --- done.
                   --- intros Hq. exfalso. apply Hq, HDq, Hy2D.
                   --- done.
                   --- done.
             ++ assert (D'' = D) as ED'' by (unfold D''; first [reflexivity|by case_decide]).
                rewrite ED'', hforget_hsty1_out by (by rewrite ech_edual). left.
                exists S1, S2, x, ca1, cm1, ca2, cm2, S'. split_and!.
                --- by rewrite hforget_lookup_ifc.
                --- by rewrite hforget_lookup_ifc.
                --- done.
                --- done.
                --- intros Hq. apply HS'1, HCb2. by rewrite <-Ey'.
                --- intros Hq. apply HS'2, HCb2'; by rewrite <-Ey'.
                --- done.
          -- (* y1 the image of b2 *)
             assert (y1 = h b2) as Ey' by (by rewrite Ey1, <-Eb2).
             rewrite EG, EGs, <-Ey. rewrite <-Ey in Fb1, Feb, Hb1q, Nb1D, Hsrq. rewrite <-Ey' in Fb2, HDb2, HCb2, HCb2', Hpr2.
             assert (ech y2 ∉ D) as Ny2D by exact Nb1D.
             assert (hsty1 (edual y2) sres (gren h Ξ) = gren h Ξ) as Esr2 by (by apply (hsty1_sres _ _ heb)).
             destruct (decide (ech y1 ∈ D)) as [Hy1D|Ny1D].
             ++ assert (D' = (D ∖ {[ech y1]}) ∪ {[ech y2]}) as ED' by (unfold D'; first [reflexivity|by case_decide]).
                rewrite ED'.
                set (Z := delete y1 (delete y2 (hsty1 (edual y2) S' (gren h Ξ)))).
                assert (hforget ((D ∖ {[ech y1]}) ∪ {[ech y2]}) (kmapr (csub y1 y2) Z) =
                        kmapr (csub y1 y2) (hforget (D ∪ {[ech y2]}) Z)) as EZ.
                { change (kmapr (csub y1 y2) Z) with (gren (csub y1 y2) Z).
                  change (kmapr (csub y1 y2) (hforget (D ∪ {[ech y2]}) Z)) with (gren (csub y1 y2) (hforget (D ∪ {[ech y2]}) Z)).
                  apply gren_hforget; [apply kinj_csub; unfold Z; rewrite !dom_delete_L; clear -y1; set_solver|].
                  intros o Ho. unfold Z in Ho. rewrite !dom_delete_L in Ho.
                  destruct (csub_cases' y1 y2 o) as [(-> & ->)|[(-> & _)|(Na & Nb & ->)]]; [|clear -Ho; set_solver|].
                  - rewrite ech_edual. clear -Hy1D. set_solver.
                  - assert (ech o ≠ ech y1) as Ne.
                    { intros E. apply ech_eq in E as [E|E]; [done|]. apply Na. by rewrite E, edual_edual. }
                    clear -Ne. set_solver. }
                rewrite EZ. unfold Z. rewrite !hforget_delete.
                assert (hforget (D ∪ {[ech y2]}) (gren h Ξ) = Ξq) as EF.
                { apply hforget_add_sres. intros o he E Eo. by apply (Hsrq o he E). }
                assert (ssub S2 S') as Hs2 by (apply HS'1, HDb2; done).
                destruct (Hpr2 Hy1D) as (heq & Feq & Pq).
                destruct (decide (idle S2)) as [Hi2|Hi2].
                ** (* b2 idle: q releases the channel of y2 *)
                   rewrite hforget_hsty1_idle by (first [rewrite ech_edual; apply elem_of_union_r, elem_of_singleton; done|by apply (idle_ssub _ _ Hs2)]).
                   rewrite EF. apply hlink_rel1.
                   --- intros Hin. apply elem_of_dom in Hin as [he' E']. apply hforget_lookup_Some in E' as (he0 & E0 & [[HK _]|(_ & Hnn & _)]); [done|].
                       rewrite Fb2 in E0. injection E0 as <-. by apply Hnn.
                   --- done.
                   --- intros Hin. apply elem_of_dom in Hin as [he' E']. apply hforget_lookup_Some in E' as (he0 & E0 & [[HK _]|(_ & Hnn & _)]); [by rewrite ech_edual in HK|].
                       rewrite Feq in E0. injection E0 as <-. apply Hnn.
                       destruct Pq as [[_ Hsq]|[_ I]]; [|done]. simpl in Hsq. rewrite <-(idle_ssub _ _ Hsq). by apply idle_dual_f.
                   --- assert (idle heq.2.1.1) as Hiq.
                       { destruct Pq as [[_ Hsq]|[_ I]]; [|done]. simpl in Hsq. rewrite <-(idle_ssub _ _ Hsq). by apply idle_dual_f. }
                       rewrite filter_ech_delete, kmapr_csub_id.
                       { rewrite (delete_id _ y1); [done|]. rewrite lookup_delete_ne; [|intros E; apply Ny2D; by rewrite E].
                         rewrite lookup_delete_ne; [|intros E; apply Ny2D; by rewrite <-ech_edual, E].
                         apply hforget_lookup_None. right. eexists. split; [exact Fb2|]. done. }
                       intros k Hk1. rewrite !dom_delete_L in Hk1. intros E. symmetry in E. apply ech_eq in E as [->| ->].
                       +++ rewrite !elem_of_difference, !elem_of_singleton in Hk1; destruct Hk1 as [[_ HB1] HC1]; by apply HC1.
                       +++ apply elem_of_difference in Hk1 as [Hk1 _]. apply elem_of_difference in Hk1 as [Hk1 _].
                           apply elem_of_difference in Hk1 as [Hk1 _]. apply elem_of_dom in Hk1 as [he' E'].
                           apply hforget_lookup_Some in E' as (he0 & E0 & [[HK _]|(_ & Hnn & _)]); [by rewrite ech_edual in HK|].
                           rewrite Feq in E0. injection E0 as <-. by apply Hnn.
                ** (* b2 live *)
                   assert (¬ idle S') as HiS' by (by rewrite <-(idle_ssub _ _ Hs2)).
                   rewrite hforget_hsty1_live; [|rewrite ech_edual; apply elem_of_union_r, elem_of_singleton; done|done|].
                   2:{ intros he E. rewrite Feb in E. injection E as <-. rewrite Hebs. apply sres_live. }
                   rewrite EF.
                   assert (¬ idle heq.2.1.1) as Hiq.
                   { destruct Pq as [[_ Hsq]|[I _]]; [|done]. simpl in Hsq. rewrite <-(idle_ssub _ _ Hsq). by rewrite idle_dual_f. }
                   assert (Ξq !! edual y2 = Some (heb.1, ((sres, heb.2.1.2), heb.2.2))) as Feb'.
                   { rewrite hforget_lookup_ifc by (by rewrite ech_edual). rewrite Feb. destruct heb as [? [[? ?] ?]]. simpl in Hebs. by subst. }
                   rewrite (hsty1_sres _ _ _ Feb') by done.
                   left. exists sres, sres, (x‾), ca2, cm2, ca1, cm1, sres. rewrite pt_dual_dual. split_and!.
                   --- apply hforget_lookup_Some. eexists. split; [exact Fb2|]. right. simpl. by split_and!.
                   --- rewrite hforget_lookup_ifc by done. by rewrite <-ES1.
                   --- done.
                   --- done.
                   --- intros Hq. exfalso. by apply Hq.
                   --- done.
                   --- f_equal. f_equal. f_equal. symmetry. apply (hsty1_sres _ _ (heq.1, ((sres, heq.2.1.2), heq.2.2))); [|done].
                       apply hforget_lookup_Some. eexists. split; [exact Feq|]. right. split_and!; [by rewrite ech_edual|done|done].
             ++ (* b2 restricted *)
                assert (D' = D) as ED' by (unfold D'; first [reflexivity|by case_decide]).
                assert (ech b2 ∈ Cp) as Hb2C.
                { by apply HCb2'. }
                assert (S' = sres) as -> by by apply HS'2.
                assert (S2 = sres) as -> by (apply (hk_shape Hk0 b2 i S2 (x‾) (ca2, cm2)); done).
                rewrite ED', Esr2. left. exists sres, sres, (x‾), ca2, cm2, ca1, cm1, sres. rewrite pt_dual_dual. split_and!.
                --- by rewrite hforget_lookup_ifc.
                --- rewrite hforget_lookup_ifc by done. by rewrite <-ES1.
                --- done.
                --- done.
                --- intros Hq. exfalso. by apply Hq.
                --- done.
                --- change (kmapr (csub y1 y2) ?X) with (gren (csub y1 y2) X).
                    rewrite (gren_hforget (csub y1 y2) D D).
                    2:{ apply kinj_csub; rewrite !dom_delete_L; clear -y1; set_solver. }
                    2:{ intros o Ho. destruct (csub_cases' y1 y2 o) as [(-> & ->)|[(-> & ->)|(_ & _ & ->)]]; [| |done];
                        rewrite ?ech_edual; split; intros A; exfalso; [by apply Ny2D|by apply Ny1D|by apply Ny2D|by apply Ny1D]. }
                    rewrite !hforget_delete. f_equal. f_equal. f_equal. symmetry.
                    destruct (proj1 (elem_of_dom _ (edual b2)) (hk_restr Hk0 b2 Hb2C Hb2d)) as [heb2 Heb2].
                    apply (hsty1_sres _ _ heb2).
                    { rewrite hforget_lookup_ifc by (by rewrite ech_edual). rewrite Ey', <-Hd. by apply gren_lookup. }
                    destruct heb2 as [t2 [[S2' x2] fm2]]. simpl. apply (hk_shape Hk0 (edual b2) t2 S2' x2 fm2); [by rewrite ech_edual|done].
        * (* the pairs *)
          assert (y1 ≠ y2) as Nyy.
          { intros E. apply Nb12. destruct Hy as [(Eb1 & Eb2 & Ey)|(Eb1 & Eb2 & Ey)].
            - assert (y2 = h b2) as Ey' by (by rewrite Ey2, <-Eb2). symmetry. apply Hib1; [by left|]. by rewrite <-Ey, <-Ey', E.
            - assert (y1 = h b2) as Ey' by (by rewrite Ey1, <-Eb2). symmetry. apply Hib1; [by left|]. by rewrite <-Ey, <-Ey', E. }
          apply (hdpairs_link y1 y2 h' D' _ (gren h Ξs)); [exact Nyy|exact Hkp|exact EG| |].
          -- intros c Hc N1 N2. assert (c ∈ D) as HcD by (unfold D' in Hc; case_decide; set_solver).
             rewrite EGs. apply hpaired_hsty1; [|by apply (hpaired_q N HN)].
             rewrite ech_edual. intros E. apply (notD b1 Hb1). by rewrite E.
          -- intros Hy2D' Nc he1 he2 F1 F2. rewrite EGs in F1, F2. destruct Hy as [(Eb1 & Eb2 & Ey)|(Eb1 & Eb2 & Ey)].
             ++ assert (ech y2 ∈ D) as Hy2D.
                { unfold D' in Hy2D'. case_decide as Hy1D; [|done]. exfalso. apply (notD b1 Hb1). by rewrite <-Ey. }
                unfold hsty1 in F1, F2. rewrite Ey, lookup_alter_eq, Feb in F1. injection F1 as <-.
                rewrite lookup_alter_ne in F2 by (rewrite <-Ey; intros E; apply edual_inj in E; apply Nc; by rewrite E).
                rewrite Ey2, <-Eb2 in F2, Hy2D.
                assert (ssub S2 S') as HsS by (by apply HS'1, HDb2).
                destruct (hpaired_q N HN (ech (h b2)) Hy2D (h b2) _ he2 eq_refl Fb2 F2) as [[Tq Uq]|[I1 I2]]; simpl in *.
                ** left. split; simpl.
                   --- exact (tlink_tpair ca1 ca2 cm1 cm2 heb.2.2.2 he2.2.2.2 GL1 GL2 C1 C2 Tp Tq).
                   --- eapply ssub_trans; [apply ssub_dual, HsS|exact Uq].
                ** right. split; simpl; [by rewrite <-(idle_ssub _ _ HsS)|done].
             ++ assert (ech y1 ∈ D) as Hy1D.
                { unfold D' in Hy2D'. case_decide as Hy1D; [done|]. exfalso. apply (notD b1 Hb1). by rewrite <-Ey. }
                unfold hsty1 in F1, F2. rewrite <-Ey, lookup_alter_eq, Ey, Feb in F2. injection F2 as <-.
                rewrite lookup_alter_ne in F1 by (rewrite <-Ey; intros E; apply edual_inj in E; apply Nc; by rewrite E).
                rewrite Ey1, <-Eb2 in F1, Hy1D.
                assert (ssub S2 S') as HsS by (by apply HS'1, HDb2).
                destruct (hpaired_q N HN (ech (h b2)) Hy1D (h b2) _ he1 eq_refl Fb2 F1) as [[Tq Uq]|[I1 I2]]; simpl in *.
                ** left. split; simpl.
                   --- apply tpair_comm. exact (tlink_tpair ca1 ca2 cm1 cm2 heb.2.2.2 he1.2.2.2 GL1 GL2 C1 C2 Tp Tq).
                   --- eapply ssub_trans; [|apply HsS]. apply ssub_dual in Uq. by rewrite dual_involutive in Uq.
                ** right. split; simpl; [done|by rewrite <-(idle_ssub _ _ HsS)].
      + (* b1 released, b2 restricted: the channel of b2 is released *)
        assert (edual b1 ∉ dom Ξ) as Nb1' by (intros A; by apply Nb1, Hb1e).
        assert (hd b2) as Hhb2 by (by right; right).
        assert (edual b2 ∈ dom Ξ → b2 ∈ dom Ξ) as Hb2e.
        { intros A. rewrite <-(edual_edual b2). apply (hk_restr Hk0 (edual b2)); [by rewrite ech_edual|done]. }
        assert ((y1 = h b1 ∧ y2 = h b2) ∨ (y1 = h b2 ∧ y2 = h b1)) as Hyy.
        { destruct Hy as [(Eb1 & Eb2 & Ey)|(Eb1 & Eb2 & Ey)]; [left|right]; split; try done.
          - rewrite Eb2. apply R2. by rewrite <-Eb2.
          - rewrite Eb2. apply R1. by rewrite <-Eb2. }
        assert (∀ o, o ∈ dom Ξ → ech o ≠ ech b1) as Nob1.
        { intros o Ho E. symmetry in E. apply ech_eq in E as [->| ->]; done. }
        assert (∀ c, c ∈ Cp → ∀ o, o ∈ dom Ξ → ech o ≠ c ↔ ech (h o) ≠ ech (h (EPos c))) as Hcc.
        { intros c Hc o Ho. split; intros A B; apply A; [by apply (Hch o c (or_introl Ho) Hc)|]. by rewrite (gch_ech o), B. }
        set (Ξp' := filter (λ oe : cend * hentry, ech oe.1 ≠ ech b2) Ξ).
        assert (∀ o, o ∈ dom Ξp' → o ∈ dom Ξ ∧ ech o ≠ ech b2) as HdP.
        { intros o [he E]%elem_of_dom. apply map_lookup_filter_Some in E as [E A]. split; [by eapply elem_of_dom_2|done]. }
        assert (gren h' Ξp' = gren h Ξp') as Eh'.
        { apply gren_ext. intros o Ho. destruct (HdP o Ho) as [Ho1 Ho2]. unfold h'. simpl. apply csub_ne.
          destruct Hyy as [[-> _]|[-> _]].
          - apply Hnu; [done|by apply Nob1].
          - intros E. apply Ho2. by apply (Hch2 o b2 (or_introl Ho1) (or_intror Hb2C) Hb2C). }
        assert (gren h Ξp' = filter (λ oe : cend * hentry, ech oe.1 ≠ ech (h b2)) (gren h Ξ)) as Eg.
        { apply gren_filter_key; [done|]. intros o he Ho. simpl. rewrite (gch_ech b2). by apply Hcc. }
        assert (D' = D) as ED'.
        { unfold D'. rewrite decide_False; [done|]. destruct Hyy as [[-> _]|[-> _]]; [done|by apply notD]. }
        assert (∀ c, c ∈ Cp → (∀ o, ech o = c → o ∉ dom Ξ) → ∀ k, k ∈ dom Ξq → ech k ≠ gch h c) as Hnoq.
        { intros c Hc Hno k Hk1 E. apply (dom_hforget D (gren h Ξ)) in Hk1. rewrite gren_dom in Hk1 by done.
          apply elem_of_map in Hk1 as (u & -> & Hu). apply (Hno u); [|done]. by apply (Hch u c (or_introl Hu) Hc). }
        split_and!.
        * apply senv_eqv_of_eq. simpl. unfold Ξp'. apply mproj_hifc_eq. intros o. rewrite !lookup_hfst, map_lookup_filter. unfold C'.
          destruct (decide (ech o = ech b1)) as [Eo|Eo].
          -- rewrite (decide_False (P := ech o ∈ Cp ∖ {[ech b1]})) by set_solver. rewrite (decide_True (P := ech o ∈ Cp)) by (by rewrite Eo).
             destruct (Ξ !! o) eqn:E; [|done]. exfalso. apply (Nob1 o); [by eapply elem_of_dom_2|done].
          -- rewrite (decide_ext (ech o ∈ Cp ∖ {[ech b1]}) (ech o ∈ Cp)) by set_solver. case_decide as Hc; [done|].
             destruct (Ξ !! o); simpl; [|done]. rewrite option_guard_True; [done|]. simpl. intros E. apply Hc. by rewrite E.
        * rewrite ED', Eh', Eg. assert (hforget D (filter (λ oe : cend * hentry, ech oe.1 ≠ ech (h b2)) (gren h Ξ)) =
            filter (λ oe : cend * hentry, ech oe.1 ≠ ech (h b2)) Ξq) as ->.
          { apply hforget_filter_key. intros; simpl; tauto. }
          destruct Hyy as [[-> ->]|[-> ->]].
          -- apply hlink_rel1; [apply Hnq', Hnq; [done|by right]|by apply Hfwd| |done].
             rewrite <-Hd. apply Hnq', Hnq; [done|right; by rewrite ech_edual].
          -- destruct (decide (b2 ∈ dom Ξ)) as [Hb2d|Nb2d].
             ++ apply hlink_rel2.
                ** apply elem_of_dom in Hb2d as [he2 E2]. apply (elem_of_dom_2 _ _ he2).
                   rewrite hforget_lookup_ifc by (by apply notD). by apply gren_lookup.
                ** by apply Hfwd.
                ** apply Hnq', Hnq; [done|by right].
                ** rewrite <-Hd. apply Hnq', Hnq; [done|right; by rewrite ech_edual].
                ** done.
             ++ assert (∀ k, k ∈ dom Ξq → ech k ≠ ech (h b2)) as NA.
                { intros k Hk1. rewrite (gch_ech b2). apply (Hnoq (ech b2) Hb2C); [|done].
                  intros o Eo. symmetry in Eo. apply ech_eq in Eo as [->| ->]; [done|]. intros A. by apply Nb2d, Hb2e. }
                assert (∀ k, k ∈ dom Ξq → ech k ≠ ech (h b1)) as NB.
                { intros k Hk1. rewrite (gch_ech b1). apply (Hnoq (ech b1) Hb1); [|done].
                  intros o Eo. symmetry in Eo. apply ech_eq in Eo as [->| ->]; done. }
                apply hlink_rel1; [apply Hnq', Hnq; [done|by right]|by apply Hfwd| |].
                { rewrite <-Hd. apply Hnq', Hnq; [intros A; by apply Nb2d, Hb2e|right; by rewrite ech_edual]. }
                by rewrite (filter_ech_none _ _ NA), (filter_ech_none _ _ NB).
        * rewrite ED'. apply (hdpairs_ext h); [|apply (hdpairs_shD h D Ξ); [apply hshD_sub, map_filter_subseteq|done]].
          intros o Ho. destruct (HdP o Ho) as [Ho1 Ho2]. unfold h'. simpl. apply csub_ne. destruct Hyy as [[-> _]|[-> _]].
          -- apply Hnu; [done|by apply Nob1].
          -- intros E. apply Ho2. by apply (Hch2 o b2 (or_introl Ho1) (or_intror Hb2C) Hb2C).
      + (* b1 released, b2 an idle interface end acquired again *)
        assert (edual b1 ∉ dom Ξ) as Nb1' by (intros A; by apply Nb1, Hb1e).
        assert (b2 ∈ dom Ξ) as Hb2d by (by eapply elem_of_dom_2).
        assert (hd b2) as Hhb2 by (by apply held_hd).
        assert ((y1 = h b1 ∧ y2 = h b2) ∨ (y1 = h b2 ∧ y2 = h b1)) as Hyy.
        { destruct Hy as [(Eb1 & Eb2 & Ey)|(Eb1 & Eb2 & Ey)]; [left|right]; split; try done.
          - rewrite Eb2. apply R2. by rewrite <-Eb2.
          - rewrite Eb2. apply R1. by rewrite <-Eb2. }
        assert (∀ o, o ∈ dom Ξ → ech o ≠ ech b1) as Nob1.
        { intros o Ho E. symmetry in E. apply ech_eq in E as [->| ->]; done. }
        assert (ech (h b2) ∉ (set_map (gch h) Cp : gset chan)) as Nb2g.
        { intros (c & Ec & Hc)%elem_of_map. apply Hb2C. by rewrite (Hch b2 c (or_introl Hb2d) Hc Ec). }
        set (he2n := (t, ((S', x), fm'))).
        assert (idle S') as HiS' by (by rewrite <-(idle_ssub _ _ Hss)).
        assert (kinj h (<[b2 := he2n]> Ξ)) as K2 by (apply (kinj_dom h Ξ); [rewrite dom_insert_L; set_solver|done]).
        assert (gren h (<[b2 := he2n]> Ξ) = <[h b2 := he2n]> (gren h Ξ)) as Eg by (by apply gren_insert).
        assert (∀ k, k ∈ dom Ξq → ech k ≠ ech (h b1)) as Nq1.
        { intros k Hk1 E. apply (dom_hforget D (gren h Ξ)) in Hk1. rewrite gren_dom in Hk1 by done.
          apply elem_of_map in Hk1 as (u & -> & Hu). apply (Nob1 u Hu). by apply Hcb1. }
        (* the fused partner of b2, when b2 is fused *)
        assert (ech (h b2) ∈ D → edual (h b2) ∉ dom Ξq ∧ h b2 ∉ dom Ξq ∧ ∃ u', u' ∈ dom Ξ ∧ h u' = edual (h b2) ∧
          ∀ he, Ξ !! u' = Some he → idle he.2.1.1) as Hpart.
        { intros HD. destruct (hD_held (edual (h b2))) as [heq Feq]; [by rewrite ech_edual|].
          destruct (gren_lookup_inv _ _ _ _ Feq) as (u' & Eu' & Hu').
          assert (Ξq !! h b2 = None) as N2.
          { apply hforget_lookup_None. right. eexists. split; [by apply gren_lookup|]. done. }
          pose proof (hpaired_q N HN (ech (h b2)) HD (h b2) _ heq eq_refl ltac:(by apply gren_lookup) Feq) as Pq.
          assert (idle heq.2.1.1) as Hiq.
          { destruct Pq as [[_ Hsq]|[_ I]]; [|done]. simpl in Hsq. rewrite <-(idle_ssub _ _ Hsq). by apply idle_dual_f. }
          split_and!.
          - apply not_elem_of_dom, hforget_lookup_None. right. eexists. split; [exact Feq|]. split; [by rewrite ech_edual|done].
          - by apply not_elem_of_dom.
          - exists u'. split_and!; [by eapply elem_of_dom_2|done|]. intros he E. rewrite Hu' in E. by injection E as <-. }
        split_and!.
        * (* the interface *)
          intros o. simpl. rewrite !lookup_mproj_hifc, !lookup_hfst. unfold C'.
          destruct (decide (o = b2)) as [->|Nob2].
          -- rewrite lookup_insert_eq, G2. rewrite !decide_False by set_solver. simpl. constructor. split; [done|].
             simpl. apply seqv_sym. exact (ssub_df _ _ Hss).
          -- rewrite lookup_insert_ne by done. destruct (decide (ech o = ech b1)) as [Eo|Eo].
             ++ rewrite (decide_False (P := ech o ∈ Cp ∖ {[ech b1]})) by set_solver. rewrite (decide_True (P := ech o ∈ Cp)) by (by rewrite Eo).
                destruct (Ξ !! o) eqn:E; [|constructor]. exfalso. apply (Nob1 o); [by eapply elem_of_dom_2|done].
             ++ rewrite (decide_ext (ech o ∈ Cp ∖ {[ech b1]}) (ech o ∈ Cp)) by set_solver.
                case_decide; [constructor|]. destruct (Ξ !! o); simpl; constructor. split; [done|apply seqv_refl].
        * destruct Hyy as [[Ey1 Ey2]|[Ey1 Ey2]].
          -- (* y1 the image of b1 *)
             assert (D' = D) as ED' by (unfold D'; rewrite decide_False; [done|by rewrite Ey1]).
             assert (gren h' (<[b2 := he2n]> Ξ) = gren h (<[b2 := he2n]> Ξ)) as Eh'.
             { apply gren_ext. intros o Ho. rewrite dom_insert_L in Ho. unfold h'. simpl. apply csub_ne. rewrite Ey1.
               apply elem_of_union in Ho as [->%elem_of_singleton|Ho]; [|apply Hnu; [done|by apply Nob1]].
               apply Hnu; [done|by apply Nob1]. }
             rewrite ED', Eh', Eg, Ey1, Ey2.
             destruct (decide (ech (h b2) ∈ D)) as [HD|ND].
             ++ destruct (Hpart HD) as (Nq2' & Nq2 & _).
                rewrite hforget_insert_idle by done. apply hlink_rel1.
                ** apply Hnq', Hnq; [done|by right].
                ** by apply HDq.
                ** rewrite <-Hd. apply Hnq', Hnq; [done|right; by rewrite ech_edual].
                ** rewrite filter_ech_delete. rewrite (delete_id _ (edual (h b2))); [done|by apply not_elem_of_dom].
             ++ rewrite hforget_insert by done. apply hlink_acq.
                ** apply Hnq', Hnq; [done|by right].
                ** rewrite Eq1. intros [Hg|Hg]%elem_of_union; [by apply Nb2g|done].
                ** exists t, j, S2, x, fm, S', fm'. split_and!; [|done..].
                   rewrite hforget_lookup_ifc by done. by apply gren_lookup.
          -- (* y1 the image of b2, on a channel of D *)
             assert (ech (h b2) ∈ D) as HD.
             { rewrite <-Ey1. rewrite Eq1 in Hy1. apply elem_of_union in Hy1 as [Hg|Hg]; [|done]. by rewrite Ey1 in Hg. }
             destruct (Hpart HD) as (Nq2' & Nq2 & u' & Hu'd & Eu' & Hiu').
             assert (D' = (D ∖ {[ech y1]}) ∪ {[ech y2]}) as ED' by (unfold D'; rewrite decide_True; [done|by rewrite Ey1]).
             assert (∀ k, k ∈ dom Ξq → ech k ≠ ech y1) as NqY1.
             { intros k Hk1 E. symmetry in E. rewrite Ey1 in E. apply ech_eq in E as [->| ->]; done. }
             assert (∀ k, k ∈ dom Ξq → ech k ≠ ech y2) as NqY2 by (rewrite Ey2; exact Nq1).
             assert (ech y1 ≠ ech y2) as Ny12.
             { rewrite Ey1, Ey2. intros E. apply Hb2C. rewrite (Hcb1 b2 Hb2d E). done. }
             assert (∀ k, k ∈ dom (gren h Ξ) → ech k ≠ ech y2) as NgY2.
             { intros k Hk1 E. rewrite gren_dom in Hk1 by done. apply elem_of_map in Hk1 as (u & -> & Hu).
               apply (Nob1 u Hu). apply Hcb1; [done|by rewrite E, Ey2]. }
             assert (gren h' (<[b2 := he2n]> Ξ) = kmapr (csub y1 y2) (<[y1 := he2n]> (gren h Ξ))) as Eh'.
             { change (kmapr (csub y1 y2) ?X) with (gren (csub y1 y2) X). rewrite <-Ey1 in Eg. rewrite <-Eg.
               rewrite gren_gren; [done|done|]. rewrite Eg.
               apply kinj_csub2; [done| |]; rewrite dom_insert_L; apply not_elem_of_union; split.
               - rewrite not_elem_of_singleton. intros E. apply Ny12. by rewrite <-E.
               - intros Hin. by apply (NgY2 y2).
               - rewrite not_elem_of_singleton. intros E. apply Ny12. by rewrite <-E, ech_edual.
               - intros Hin. apply (NgY2 (edual y2)); [done|by rewrite ech_edual]. }
             rewrite ED', Eh'.
             change (kmapr (csub y1 y2) ?X) with (gren (csub y1 y2) X).
             rewrite (gren_hforget (csub y1 y2) _ (D ∪ {[ech y2]})).
             2:{ apply kinj_csub2; [done| |]; rewrite dom_insert_L; apply not_elem_of_union; split.
                 - rewrite not_elem_of_singleton. intros E. apply Ny12. by rewrite <-E.
                 - intros Hin. by apply (NgY2 y2).
                 - rewrite not_elem_of_singleton. intros E. apply Ny12. by rewrite <-E, ech_edual.
                 - intros Hin. apply (NgY2 (edual y2)); [done|by rewrite ech_edual]. }
             2:{ intros o Ho. destruct (csub_cases' y1 y2 o) as [(-> & ->)|[(-> & ->)|(Na & Nb & ->)]].
                 - rewrite ech_edual. rewrite Ey1 at 2. clear -HD. set_solver.
                 - rewrite ech_edual. rewrite Ey1. clear -HD. set_solver.
                 - assert (ech o ≠ ech y1) as Ne.
                   { intros E. symmetry in E. apply ech_eq in E as [->| ->]; done. }
                   assert (ech o ≠ ech y2) as Ne2.
                   { rewrite dom_insert_L in Ho. apply elem_of_union in Ho as [->%elem_of_singleton|Ho]; [done|by apply NgY2]. }
                   clear -Ne Ne2. set_solver. }
             rewrite hforget_insert_idle by (first [clear -HD Ey1; rewrite Ey1; set_solver|done]).
             rewrite hforget_add_sres.
             2:{ intros o he E Eo. exfalso. apply (NgY2 o); [by eapply elem_of_dom_2|done]. }
             rewrite (delete_id _ y1); [|apply not_elem_of_dom; by rewrite Ey1].
             change (gren (csub y1 y2) Ξq) with (kmapr (csub y1 y2) Ξq). rewrite kmapr_csub_id by exact NqY1.
             apply hlink_rel1.
             ++ rewrite Ey1. exact Nq2.
             ++ rewrite Ey2. by apply Hfwd.
             ++ rewrite Ey1. exact Nq2'.
             ++ by rewrite filter_ech_none.
        * (* the pairs *)
          assert (∀ u, u ∈ dom Ξ → ech (h u) = ech (h b2) → u = b2 ∨ h u = edual (h b2)) as Hb2u.
          { intros u Hu E. symmetry in E. apply ech_eq in E as [E|E]; [left|by right].
            apply hinj; [apply (held_pheld (Cp, M) Ξ); done|apply (held_pheld (Cp, M) Ξ); done|done]. }
          destruct Hyy as [[Ey1 Ey2]|[Ey1 Ey2]].
          -- assert (D' = D) as ED' by (unfold D'; rewrite decide_False; [done|by rewrite Ey1]).
             rewrite ED'. apply (hdpairs_ext h).
             { intros o Ho. rewrite dom_insert_L in Ho. unfold h'. simpl. apply csub_ne. rewrite Ey1.
               apply elem_of_union in Ho as [->%elem_of_singleton|Ho]; apply Hnu; first [done|by apply Nob1]. }
             destruct (decide (ech (h b2) ∈ D)) as [HD|ND].
             ++ destruct (Hpart HD) as (_ & _ & u' & Hu'd & Eu' & Hiu').
                intros o o' he he' HDo Eo F1 F2.
                apply lookup_insert_Some in F1 as [[<- <-]|[No F1]]; apply lookup_insert_Some in F2 as [[<- <-]|[No' F2]].
                ** exfalso. by apply (edual_ne (h b2)).
                ** right. split; [done|]. assert (o' = u') as ->.
                   { apply hinj; [apply (held_pheld (Cp, M) Ξ); by eapply elem_of_dom_2|apply (held_pheld (Cp, M) Ξ); done|by rewrite Eo, Eu']. }
                   by apply Hiu'.
                ** right. split; [|done]. assert (o = u') as ->.
                   { apply hinj; [apply (held_pheld (Cp, M) Ξ); by eapply elem_of_dom_2|apply (held_pheld (Cp, M) Ξ); done|].
                     by rewrite Eu', Eo, edual_edual. }
                   by apply Hiu'.
                ** exact (Hz0 o o' he he' HDo Eo F1 F2).
             ++ apply (hdpairs_shD h D Ξ); [|done]. apply hshD_insert; [done|apply hshD_refl].
          -- assert (ech (h b2) ∈ D) as HD.
             { rewrite <-Ey1. rewrite Eq1 in Hy1. apply elem_of_union in Hy1 as [Hg|Hg]; [|done]. by rewrite Ey1 in Hg. }
             destruct (Hpart HD) as (_ & _ & u' & Hu'd & Eu' & Hiu').
             assert (D' = (D ∖ {[ech y1]}) ∪ {[ech y2]}) as ED' by (unfold D'; rewrite decide_True; [done|by rewrite Ey1]).
             assert (u' ≠ b2) as Nub.
             { intros ->. by apply (edual_ne (h b2)). }
             assert (∀ u he, (<[b2 := he2n]> Ξ) !! u = Some he → u = b2 ∨ u = u' → idle he.2.1.1) as Hidu.
             { intros u he E [->| ->].
               - rewrite lookup_insert_eq in E. by injection E as <-.
               - rewrite lookup_insert_ne in E by done. by apply Hiu'. }
             assert (∀ u, u ∈ dom (<[b2 := he2n]> Ξ) → u ∈ dom Ξ) as Hdi.
             { intros u Hu. rewrite dom_insert_L in Hu. apply elem_of_union in Hu as [->%elem_of_singleton|Hu]; done. }
             assert (∀ u, u ∈ dom Ξ → ech (h u) ≠ ech y2) as NoY2.
             { intros u Hu E. apply (Nob1 u Hu). apply Hcb1; [done|by rewrite E, Ey2]. }
             assert (∀ u, u ∈ dom Ξ → ech (h u) = ech y1 → u = b2 ∨ u = u') as Hon.
             { intros u Hu E. rewrite Ey1 in E. destruct (Hb2u u Hu E) as [?|E']; [by left|right].
               apply hinj; [apply (held_pheld (Cp, M) Ξ); done|apply (held_pheld (Cp, M) Ξ); done|by rewrite E', Eu']. }
             rewrite ED'. intros o o' he he' HDo Eo F1 F2.
             pose proof (Hdi o (elem_of_dom_2 _ _ _ F1)) as Hod. pose proof (Hdi o' (elem_of_dom_2 _ _ _ F2)) as Hod'.
             destruct (decide (ech (h o) = ech y1)) as [Eo1|Eo1].
             ++ assert (ech (h o') = ech y1) as Eo1'.
                { destruct (decide (ech (h o') = ech y1)) as [?|N']; [done|]. exfalso.
                  unfold h' in Eo. simpl in Eo. rewrite (csub_ne y1 y2 (h o')) in Eo by done.
                  apply (NoY2 o' Hod'). rewrite Eo, ech_edual. by apply csub_ech. }
                right. split; [apply (Hidu o he F1)|apply (Hidu o' he' F2)]; by apply Hon.
             ++ assert (ech (h o') ≠ ech y1) as Eo1'.
                { intros E'. unfold h' in Eo. simpl in Eo. rewrite (csub_ne y1 y2 (h o)) in Eo by done.
                  apply (NoY2 o Hod). rewrite <-(ech_edual (h o)), <-Eo. by apply csub_ech. }
                unfold h' in HDo, Eo. simpl in HDo, Eo. rewrite !csub_ne in Eo by done. rewrite csub_ne in HDo by done.
                assert (o ≠ b2) as Nob by (intros ->; by rewrite Ey1 in Eo1).
                assert (o' ≠ b2) as Nob' by (intros ->; by rewrite Ey1 in Eo1').
                rewrite lookup_insert_ne in F1 by done. rewrite lookup_insert_ne in F2 by done.
                apply (Hz0 o o' he he'); [|done|done|done].
                apply elem_of_union in HDo as [HDo|HDo]; [set_solver|]. exfalso. apply elem_of_singleton in HDo.
                by apply (NoY2 o Hod).
      + (* b1 held, b2 restricted released: the channel of b1 is released *)
        assert (edual b2 ∉ dom Ξ) as Nb2'.
        { intros A. apply Nb2. rewrite <-(edual_edual b2). apply (hk_restr Hk0 (edual b2)); [by rewrite ech_edual|done]. }
        assert (hd b2) as Hhb2 by (by right; right).
        assert ((y1 = h b1 ∧ y2 = h b2) ∨ (y1 = h b2 ∧ y2 = h b1)) as Hyy.
        { destruct Hy as [(Eb1 & Eb2 & Ey)|(Eb1 & Eb2 & Ey)]; [left|right]; split; try done.
          - rewrite Eb2. apply R2. by rewrite <-Eb2.
          - rewrite Eb2. apply R1. by rewrite <-Eb2. }
        assert (∀ c, c ∈ Cp → ∀ o, o ∈ dom Ξ → ech o ≠ c ↔ ech (h o) ≠ ech (h (EPos c))) as Hcc.
        { intros c Hc o Ho. split; intros A B; apply A; [by apply (Hch o c (or_introl Ho) Hc)|]. by rewrite (gch_ech o), B. }
        set (Ξp' := filter (λ oe : cend * hentry, ech oe.1 ≠ ech b1) Ξ).
        assert (∀ o, o ∈ dom Ξp' → o ∈ dom Ξ ∧ ech o ≠ ech b1) as HdP.
        { intros o [he E]%elem_of_dom. apply map_lookup_filter_Some in E as [E A]. split; [by eapply elem_of_dom_2|done]. }
        assert (∀ o, o ∈ dom Ξp' → h' o = h o) as Eho.
        { intros o Ho. destruct (HdP o Ho) as [Ho1 Ho2]. unfold h'. simpl. apply csub_ne.
          destruct Hyy as [[-> _]|[-> _]].
          - by apply Hnu.
          - intros E. apply (Hch2 o b2 (or_introl Ho1) (or_intror Hb2C) Hb2C) in E.
            symmetry in E. apply ech_eq in E as [->| ->]; done. }
        assert (gren h' Ξp' = gren h Ξp') as Eh' by (by apply gren_ext).
        assert (gren h Ξp' = filter (λ oe : cend * hentry, ech oe.1 ≠ ech (h b1)) (gren h Ξ)) as Eg.
        { apply gren_filter_key; [done|]. intros o he Ho. simpl. rewrite (gch_ech b1). by apply Hcc. }
        assert (D' = D) as ED'.
        { unfold D'. rewrite decide_False; [done|]. destruct Hyy as [[-> _]|[-> _]]; [done|by apply notD]. }
        split_and!.
        * apply senv_eqv_of_eq. simpl. unfold Ξp'. apply mproj_hifc_eq. intros o. rewrite !lookup_hfst, map_lookup_filter. unfold C'.
          destruct (decide (ech o = ech b1)) as [Eo|Eo].
          -- rewrite (decide_False (P := ech o ∈ Cp ∖ {[ech b1]})) by set_solver. rewrite (decide_True (P := ech o ∈ Cp)) by (by rewrite Eo).
             destruct (Ξ !! o); simpl; [|done]. rewrite option_guard_False; [done|simpl; tauto].
          -- rewrite (decide_ext (ech o ∈ Cp ∖ {[ech b1]}) (ech o ∈ Cp)) by set_solver. case_decide as Hc; [done|].
             destruct (Ξ !! o); simpl; [|done]. by rewrite option_guard_True.
        * rewrite ED', Eh', Eg. assert (hforget D (filter (λ oe : cend * hentry, ech oe.1 ≠ ech (h b1)) (gren h Ξ)) =
            filter (λ oe : cend * hentry, ech oe.1 ≠ ech (h b1)) Ξq) as ->.
          { apply hforget_filter_key. intros; simpl; tauto. }
          destruct Hyy as [[-> ->]|[-> ->]].
          -- apply hlink_rel2.
             ++ apply elem_of_dom in Hb1d as [he1 E1]. apply (elem_of_dom_2 _ _ he1).
                rewrite hforget_lookup_ifc by done. by apply gren_lookup.
             ++ by apply Hfwd.
             ++ apply Hnq', Hnq; [done|by right].
             ++ rewrite <-Hd. apply Hnq', Hnq; [done|right; by rewrite ech_edual].
             ++ done.
          -- apply hlink_rel1; [apply Hnq', Hnq; [done|by right]|done| |done].
             rewrite <-Hd. apply Hnq', Hnq; [done|right; by rewrite ech_edual].
        * rewrite ED'. apply (hdpairs_ext h); [exact Eho|].
          apply (hdpairs_shD h D Ξ); [apply hshD_sub, map_filter_subseteq|done].
  Qed.

  Local Lemma senv_eqv_entries (Θ Θ' : senv) :
    (∀ o v, Θ !! o = Some v → ∃ v', Θ' !! o = Some v' ∧ seqe v v') → (∀ o, o ∈ dom Θ' → o ∈ dom Θ) →
    senv_eqv Θ Θ'.
  Proof.
    intros H1 H2 o. destruct (Θ !! o) as [v|] eqn:E.
    - destruct (H1 o v E) as (v' & -> & Hv). by constructor.
    - destruct (Θ' !! o) eqn:E'; [|constructor]. exfalso.
      assert (o ∈ dom Θ) as [? ?]%elem_of_dom by (apply H2; by eapply elem_of_dom_2). congruence.
  Qed.

  Local Lemma csub_collapse y1 y2 a b : csub y1 y2 a = csub y1 y2 b → a = b ∨ a = y1 ∨ a = y2 ∨ b = y1 ∨ b = y2.
  Proof.
    intros E.
    destruct (csub_cases' y1 y2 a) as [(Ea & Ra)|[(Ea & Ra)|(Na1 & Na2 & Ra)]];
    destruct (csub_cases' y1 y2 b) as [(Eb & Rb)|[(Eb & Rb)|(Nb1 & Nb2 & Rb)]];
    rewrite Ra, Rb in E; subst; try tauto.
    all: exfalso; first [by apply (edual_ne y2)|apply (edual_ne y2); by symmetry].
  Qed.
  (** An offered link of p of two interface ends a1, a2 on the held ends,
      read on q. *)
  Local Lemma off_link_hnx C i a1 a2 Ξ' : hnext C (EvOffer i (SLink ({[a1]} ∪ {[a2]}))) Ξ Ξ' →
    hghost ∅ (delete a1 (delete a2 Ξ)) Ξ' ∧ hlinkok i (h a1) (h a2) (gren h Ξ) ∧ a1 ≠ a2.
  Proof.
    intros (Ξ0 & (o1 & o2 & Eos & No & Hlk & ->) & Hg). cbn [cghost cpost sentc] in Hg.
    destruct (upair_cases' a1 a2 o1 o2 Eos) as [[-> ->]|[-> ->]].
    - split_and!; [done|by apply hlinkok_gren; [apply HkΞ|]|done].
    - split_and!; [by rewrite delete_delete|apply hlinkok_sym; by apply hlinkok_gren; [apply HkΞ|]|done].
  Qed.

  (** The held ends after an offered link of p, renamed: q's link. *)
  Local Lemma off_link_gren h' a1 a2 y1 y2 : a1 ∈ dom Ξ → a2 ∈ dom Ξ → a1 ≠ a2 → edual a1 ∉ dom Ξ →
    ({[y1]} ∪ {[y2]} : gset cend) = {[h a1]} ∪ {[h a2]} →
    (∀ o, o ∈ dom Ξ → o ≠ a1 → o ≠ a2 → h' o = csub y1 y2 (h o)) →
    gren h' (delete a1 (delete a2 Ξ)) = kmapr (csub y1 y2) (delete y1 (delete y2 (gren h Ξ))).
  Proof.
    intros H1 H2 N12 Nd Ey Hh.
    assert (∀ k, k ∉ dom Ξ ∨ k = a1 ∨ k = a2 → delete a1 (delete a2 Ξ) !! k = None) as LN.
    { intros k Hk. apply not_elem_of_dom. rewrite !dom_delete_L. set_solver. }
    assert (kmapr (csub a1 a2) (delete a1 (delete a2 Ξ)) = delete a1 (delete a2 Ξ)) as EK.
    { apply map_eq. intros k. rewrite lookup_kmapr_csub; [|rewrite !dom_delete_L; set_solver..|done].
      destruct (decide (k = a2)) as [->|A]; [rewrite !LN by auto; done|].
      destruct (decide (k = edual a1)) as [->|B]; [rewrite LN by auto; done|done]. }
    rewrite <-EK. apply (link_gren h h' a1 a2 y1 y2 Ξ HkΞ H1 H2 N12 Ey).
    intros o Ho N1 N2. rewrite <-Hh by done. f_equal. unfold csub.
    rewrite !decide_False; [done|done|]. intros ->. done.
  Qed.

  (** The τ clause of q at a link of q matched by an offered link of p. *)
  Local Lemma tau_link_fin i f f' y1 y2 h' D' Ξ' Σ' : ech y1 ∈ D → D' = D ∖ {[ech y1]} →
    ech y2 ∉ (set_map (gch h) Cp : gset chan) →
    (∀ he he', gren h Ξ !! y1 = Some he → gren h Ξ !! edual y1 = Some he' → he'.2.1.2 = he.2.1.2‾) →
    mat_cost_P n (c_link κ) (Pm κ cm) Xs W1 Ξ' T (Cp, <[i := f]> M) →
    mproj (hifc Cp Ξ') = Σ' → fside D' Σ' T (Cp, soup (<[i := f]> M)) →
    qfuse h' D' Σ' (Cp, <[i := f]> M) (Cq ∖ {[ech y1]}, emap (csub y1 y2) <$> <[i := f']> M') →
    (cm = None → senv_eqv (sdrop D' (kren h' Σ')) Σq) →
    (∀ N, cm = Some N → ∃ Ξ0, hlinkok i y1 y2 (gren h Ξ) ∧
       gren h' Ξ0 = kmapr (csub y1 y2) (delete y1 (delete y2 (gren h Ξ))) ∧ hghost ∅ Ξ0 Ξ') →
    TAUq (EvSolo i (LSess (SLink ({[y1]} ∪ {[y2]}))) (PickLink y1 y2)) (Cq ∖ {[ech y1]}, emap (csub y1 y2) <$> <[i := f']> M').
  Proof.
    intros Hy1D ED' Ny2g Hpt A EΞ' Hs' Hf' HNo HS. unfold TAUq. destruct (cm_cases cm) as [Hcm|[N HN]].
    - exists W1, (hlift Σq). split_and!; [apply wext_refl| |].
      + rewrite Hcm. simpl. rewrite mproj_hifc_hlift, EΣq0; [done|]. pose proof HCq as X. set_solver.
      + cbn [ev_cost tcost scost].
        eapply (at_cost_transfer κ cm n Xs Xt _ _ Ξ' _ _ _ h' D'); [done|done| | |rewrite Hcm; done| |exact A].
        * simpl. rewrite EΞ'. exact Hs'.
        * simpl. rewrite EΞ'. exact Hf'.
        * rewrite Hcm. simpl. rewrite mproj_hifc_hlift by (pose proof HCq as X; set_solver).
          rewrite hifc_hforget by (destruct Hf' as (_ & E & _); simpl in E; rewrite E; apply union_subseteq_r).
          rewrite (mproj_hifc_fused h' D' (Cp, <[i := f]> M) Ξ'); [|simpl; rewrite EΞ'; by destruct Hf'|simpl; by destruct Hf' as (_ & ? & _)].
          simpl. rewrite EΞ'. by apply HNo.
    - destruct (HS N HN) as (Ξ0 & Hlk & EG & Hgh).
      assert (hifc Cp Ξ' = hifc Cp Ξ0) as Ei by (apply (hifc_hghost Cp ∅ Ξ0 Ξ'); [apply empty_subseteq|exact Hgh]).
      assert (mproj (hifc Cp Ξ0) = Σ') as EΞ0 by (by rewrite <-Ei).
      assert (kinj h' Ξ0) as Hkp.
      { apply (fuse_kinj_held h' D' (Cp, <[i := f]> M)). simpl. rewrite EΞ0. by destruct Hf'. }
      pose proof Hlk as (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & Hss & L1 & L2).
      pose proof HkΞ as KΞ. pose proof (HokN N HN) as Hk0.
      destruct (hD_held (edual y1)) as [he1 F1]; [by rewrite ech_edual|].
      pose proof (hpaired_q N HN (ech y1) Hy1D y1 _ he1 eq_refl E1 F1) as P1. simpl in P1.
      pose proof (Hpt _ _ E1 F1) as Hpt1. simpl in Hpt1.
      assert (y1 ≠ y2) as Nyy by exact (hlinkok_ne _ _ _ _ Hlk).
      assert (ech y2 ∈ Cq ↔ ech y2 ∈ D) as Cy2.
      { rewrite Eq1. split; [intros [Hg|Hg]%elem_of_union; [done|done]|intros; by apply elem_of_union_r]. }
      assert (idle S1 ↔ idle S2) as I12. { rewrite (idle_ssub _ _ Hss). apply idle_dual_f. }
      assert (idle S1 ↔ idle he1.2.1.1) as I1e.
      { destruct P1 as [[_ Hs1]|[I1 I2]]; [|tauto]. simpl in Hs1. rewrite <-(idle_ssub _ _ Hs1). by rewrite idle_dual_f. }
      assert (∀ k he, gren h Ξ !! k = Some he → is_Some he.2.2.1 ∧ fle he.2.2.1 he.2.2.2.1 ∧ is_Some he.2.2.2.1) as Hcap.
      { intros k he E. destruct (gren_lookup_inv _ _ _ _ E) as (u & -> & Hu). apply (hk_cap Hk0 u he.2). by rewrite lookup_hview, Hu. }
      assert (∀ k he, gren h Ξ !! k = Some he → ech k ∈ D → idle he.2.1.1 → Ξq !! k = None) as HqN.
      { intros k he E HK Hi. apply hforget_lookup_None. right. by exists he. }
      assert (∀ k t S x' fm, gren h Ξ !! k = Some (t, ((S, x'), fm)) → ech k ∈ D → ¬ idle S →
        Ξq !! k = Some (t, ((sres, x'), fm))) as HqS.
      { intros k t S x' fm E HK Hi. apply hforget_lookup_Some. eexists. split; [exact E|]. right. by split_and!. }
      exists W1, (hforget D' (gren h' Ξ')). split_and!; [apply wext_refl| |].
      + rewrite HN. simpl. exists (hforget D' (gren h' Ξ')). split; [|apply hrepoint_refl].
        exists (hforget D' (gren h' Ξ0)). split; last first.
        { rewrite (hghost_empty _ _ Hgh). apply hghost_refl. }
        rewrite EG, ED'.
        destruct (decide (y2 = edual y1)) as [Eyy|Nyy'].
        * (* the two ends of one fused channel *)
          assert (kmapr (csub y1 y2) (delete y1 (delete y2 (gren h Ξ))) = delete y1 (delete y2 (gren h Ξ))) as EK.
          { apply kmapr_csub_id. intros k Hk1 E. rewrite !dom_delete_L in Hk1. symmetry in E.
            apply ech_eq in E as [->| ->]; rewrite ?Eyy, !elem_of_difference, !elem_of_singleton in Hk1;
              destruct Hk1 as [[_ HA1] HB1]; first [by apply HA1|by apply HB1]. }
          rewrite EK, !hforget_delete, Eyy, hforget_minus_del, <-Eyy.
          destruct (decide (idle S1)) as [Hi|Hi].
          -- apply hlink_rel1.
             ++ apply not_elem_of_dom. by apply (HqN y1 _ E1).
             ++ rewrite Eyy, ech_edual. by apply HDq.
             ++ rewrite <-Eyy. apply not_elem_of_dom. apply (HqN y2 _ E2); [by rewrite Eyy, ech_edual|by apply I12].
             ++ rewrite filter_ech_delete, Eyy, edual_edual. apply delete_delete.
          -- left. exists sres, sres, x, a1, m1, a2, m2, sres. split_and!.
             ++ by apply (HqS y1 i S1 x (a1, m1)).
             ++ apply (HqS y2 i S2 (x‾) (a2, m2)); [done|by rewrite Eyy, ech_edual|by rewrite <-I12].
             ++ done.
             ++ done.
             ++ intros Hq. exfalso. apply Hq, HDq. by rewrite Eyy, ech_edual.
             ++ done.
             ++ rewrite <-Eyy, delete_hsty1. symmetry. apply kmapr_csub_id. intros k Hk1 E. rewrite !dom_delete_L in Hk1. symmetry in E.
                apply ech_eq in E as [->| ->]; rewrite ?Eyy, !elem_of_difference, !elem_of_singleton in Hk1;
                  destruct Hk1 as [[_ HA1] HB1]; first [by apply HA1|by apply HB1].
        * (* the channel of y2 takes the place of that of y1 *)
          assert (ech y1 ≠ ech y2) as Nc.
          { intros E. symmetry in E. apply ech_eq in E as [E|E]; [by apply Nyy|apply Nyy'; by rewrite E, edual_edual]. }
          set (D'' := if decide (ech y2 ∈ D) then D else D ∖ {[ech y1]}).
          set (Z := delete y1 (delete y2 (gren h Ξ))).
          assert (hforget (D ∖ {[ech y1]}) (kmapr (csub y1 y2) Z) = kmapr (csub y1 y2) (hforget D'' Z)) as EZ.
          { change (kmapr (csub y1 y2) Z) with (gren (csub y1 y2) Z).
            change (kmapr (csub y1 y2) (hforget D'' Z)) with (gren (csub y1 y2) (hforget D'' Z)).
            apply gren_hforget; [apply kinj_csub; unfold Z; rewrite !dom_delete_L; clear -y1; set_solver|].
            intros o Ho. unfold Z in Ho. rewrite !dom_delete_L in Ho.
            destruct (csub_cases' y1 y2 o) as [(-> & ->)|[(-> & _)|(Na & Nb & ->)]]; [|clear -Ho; set_solver|].
            - rewrite ech_edual. unfold D''. case_decide as Hd2; clear -Hd2 Hy1D Nc; set_solver.
            - assert (ech o ≠ ech y1) as Ne.
              { intros E. symmetry in E. apply ech_eq in E as [E|E]; [by apply Nb|by apply Na]. }
              unfold D''. case_decide; clear -Ne; set_solver. }
          rewrite EZ. unfold Z. rewrite !hforget_delete.
          destruct (decide (idle S1)) as [Hi|Hi].
          -- assert (idle S2) as Hi2 by (by apply I12).
             assert (idle he1.2.1.1) as Hie by (by apply I1e).
             assert (Ξq !! y1 = None) as Nq1 by (by apply (HqN y1 _ E1)).
             assert (Ξq !! edual y1 = None) as Nq1' by (apply (HqN _ he1 F1); [by rewrite ech_edual|done]).
             assert (∀ k, k ∈ dom Ξq → ech k ≠ ech y1) as NqY1.
             { intros k Hk1 E. symmetry in E. apply ech_eq in E as [->| ->]; apply not_elem_of_dom in Hk1; done. }
             destruct (decide (ech y2 ∈ D)) as [Hy2D|Ny2D].
             ++ assert (D'' = D) as ED'' by (unfold D''; first [reflexivity|by case_decide]).
                rewrite ED''.
                destruct (hD_held (edual y2)) as [he2 F2]; [by rewrite ech_edual|].
                pose proof (hpaired_q N HN (ech y2) Hy2D y2 _ he2 eq_refl E2 F2) as P2. simpl in P2.
                assert (idle he2.2.1.1) as Hie2.
                { destruct P2 as [[_ Hs2]|[_ I2]]; [|done]. simpl in Hs2. rewrite <-(idle_ssub _ _ Hs2). by rewrite idle_dual_f. }
                assert (Ξq !! y2 = None) as Nq2 by (by apply (HqN y2 _ E2)).
                assert (Ξq !! edual y2 = None) as Nq2' by (apply (HqN _ he2 F2); [by rewrite ech_edual|done]).
                rewrite (delete_id _ y2), (delete_id _ y1) by done. rewrite kmapr_csub_id by exact NqY1.
                apply hlink_rel1; [by apply not_elem_of_dom|by apply HDq|by apply not_elem_of_dom|].
                symmetry. apply filter_ech_none. intros k Hk1 E. symmetry in E. apply ech_eq in E as [->| ->]; apply not_elem_of_dom in Hk1; done.
             ++ assert (D'' = D ∖ {[ech y1]}) as ED'' by (unfold D''; first [reflexivity|by case_decide]).
                rewrite ED''. apply hlink_acq.
                ** by apply not_elem_of_dom.
                ** by rewrite Cy2.
                ** exists he1.1, i, S2, (x‾), (a2, m2), he1.2.1.1, he1.2.2. split_and!.
                   --- by rewrite hforget_lookup_ifc.
                   --- done.
                   --- by apply ssub_idle.
                   --- apply map_eq. intros k. rewrite lookup_kmapr_csub; [|rewrite !dom_delete_L; clear -y1; set_solver..|done].
                       case_decide as Nk2; [subst k|].
                       +++ rewrite lookup_insert_eq. rewrite !lookup_delete_ne by (intros E; first [by apply (edual_ne y1)|by apply Nyy']).
                           rewrite hforget_lookup_ifc by (rewrite ech_edual; clear; set_solver). rewrite F1.
                           destruct he1 as [t1 [[S1' x1] fm1]]. simpl in *. by rewrite Hpt1.
                       +++ rewrite lookup_insert_ne by done. case_decide as Nk1; [by subst k|].
                           destruct (decide (k = y1)) as [->|Nk]; [by rewrite lookup_delete_eq|].
                           rewrite !lookup_delete_ne by done. apply hforget_lookup_ext.
                           assert (ech k ≠ ech y1) as Ne.
                           { intros E. symmetry in E. apply ech_eq in E as [E|E]; [by apply Nk|by apply Nk1]. }
                           clear -Ne. set_solver.
          -- assert (¬ idle S2) as Hi2 by (by rewrite <-I12).
             assert (¬ idle he1.2.1.1) as Hie by (by rewrite <-I1e).
             assert (mpair ((S1, x), (a1, m1)) he1.2) as [T1 U1] by (by apply mpairi_live).
             simpl in T1, U1.
             destruct (decide (ech y2 ∈ D)) as [Hy2D|Ny2D].
             ++ assert (D'' = D) as ED'' by (unfold D''; first [reflexivity|by case_decide]).
                rewrite ED''. left. exists sres, sres, x, a1, m1, a2, m2, sres. split_and!.
                ** by apply (HqS y1 i S1 x (a1, m1)).
                ** by apply (HqS y2 i S2 (x‾) (a2, m2)).
                ** done.
                ** done.
                ** intros Hq. exfalso. by apply Hq, HDq.
                ** done.
                ** do 3 f_equal. symmetry. apply (hsty1_sres _ _ (he1.1, ((sres, he1.2.1.2), he1.2.2))); [|done].
                   destruct he1 as [t1 [[S1' x1] fm1]]. by apply (HqS _ t1 S1' x1 fm1); [|rewrite ech_edual|].
             ++ assert (D'' = D ∖ {[ech y1]}) as ED'' by (unfold D''; first [reflexivity|by case_decide]).
                rewrite ED''. left. exists sres, S2, x, a1, m1, a2, m2, he1.2.1.1. split_and!.
                ** by apply (HqS y1 i S1 x (a1, m1)).
                ** by rewrite hforget_lookup_ifc.
                ** done.
                ** done.
                ** intros _. apply ssub_dual in Hss. rewrite dual_involutive in Hss. by eapply ssub_trans.
                ** intros Hq. exfalso. by apply Ny2D, Cy2.
                ** f_equal. rewrite !(delete_delete _ y1 y2). f_equal.
                   by apply hforget_minus_sty.
      + cbn [ev_cost tcost scost].
        eapply (at_cost_transfer κ cm n Xs Xt _ _ Ξ' _ _ _ h' D'); [done|done| | | |apply hcrel_refl|exact A].
        * simpl. rewrite EΞ'. exact Hs'.
        * simpl. rewrite EΞ'. exact Hf'.
        * apply hfz_of. intros N' HN'. rewrite HN in HN'. injection HN' as <-.
          apply (hdpairs_shD h' D' Ξ0).
          { rewrite (hghost_empty _ _ Hgh). apply hshD_refl. }
          apply (hdpairs_link y1 y2 h' D' Ξ0 (gren h Ξ)); [exact Nyy|exact Hkp|exact EG| |].
          -- intros c Hc _ _. apply (hpaired_q N HN). rewrite ED' in Hc. by apply elem_of_difference in Hc as [? _].
          -- intros Hy2D Nc he1' he2 F1' F2'. rewrite F1 in F1'. injection F1' as <-.
             assert (ech y2 ∈ D) as Hy2D0 by (rewrite ED' in Hy2D; by apply elem_of_difference in Hy2D as [? _]).
             pose proof (hpaired_q N HN (ech y2) Hy2D0 y2 _ he2 eq_refl E2 F2') as P2. simpl in P2.
             destruct (decide (idle S1)) as [Hi|Hi].
             ++ right. split; [by apply I1e|]. destruct P2 as [[_ Hs2]|[_ I2]]; [|done]. simpl in Hs2.
                rewrite <-(idle_ssub _ _ Hs2), idle_dual_f. by apply I12.
             ++ left. destruct P1 as [[T1 U1]|[I1 _]]; [|done]. destruct P2 as [[T2 U2]|[I2 _]]; [|exfalso; apply Hi, I12, I2].
                simpl in T1, U1, T2, U2.
                destruct (Hcap _ _ E1) as (_ & C1 & Fc1). destruct (Hcap _ _ E2) as (_ & C2 & Fc2). simpl in C1, Fc1, C2, Fc2. split.
                ** exact (tlink_tpair a1 a2 m1 m2 he1.2.2.2 he2.2.2.2 L1 L2 (conj C1 Fc1) (conj C2 Fc2) T1 T2).
                ** eapply ssub_trans; [apply ssub_dual in U1; rewrite dual_involutive in U1; exact U1|].
                   eapply ssub_trans; [exact Hss|exact U2].
  Qed.

  Local Lemma tau_link_off i e f f' y1 y2 a1 a2 :
    M !! i = Some e →
    tstep e (LSess (SLink ({[a1]} ∪ {[a2]}))) f → crel R f f' →
    R a1 y1 → R a2 y2 → ech a1 ∉ Cp → ech a2 ∉ Cp → ech y1 ∈ D →
    TAUq (EvSolo i (LSess (SLink ({[y1]} ∪ {[y2]}))) (PickLink y1 y2)) (Cq ∖ {[ech y1]}, emap (csub y1 y2) <$> <[i := f']> M').
  Proof.
    intros He Hs0 Hcf R1 R2 Na1 Na2 Hy1D.
    assert (subjs (SLink ({[a1]} ∪ {[a2]})) ## Cp) as Hsj.
    { simpl. rewrite set_map_union_L, !set_map_singleton_L. set_solver. }
    pose proof (p_act_session Cp M i e (SLink ({[a1]} ∪ {[a2]})) f He Hs0 Hsj) as Hst.
    pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H7 & _).
    destruct (H7 _ _ _ Hst) as (o1 & o2 & S1 & S2 & x0 & fm1 & fm2 & Ξ' & Eos & No & L1m & L2m & Hsd & EΞ' & Hcn & A). apply ldual_sdual in Hsd.
    assert (Σ !! o1 = Some (S1, x0)) as L1 by (apply lookup_mproj_Some; eauto).
    assert (Σ !! o2 = Some (S2, x0‾)) as L2 by (apply lookup_mproj_Some; eauto).
    simpl in A, EΞ'. rewrite ?difference_empty_L in A, EΞ'.
    assert (D ≠ ∅) as HDne by set_solver.
    destruct (proj2 Hs) as [HT Hpf].
    assert (a1 ∈ dom Σ ∧ a2 ∈ dom Σ) as [Ha1 Ha2].
    { assert (a1 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as A1 by (rewrite <-Eos; set_solver).
      assert (a2 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as A2 by (rewrite <-Eos; set_solver).
      split; [apply elem_of_union in A1 as [?%elem_of_singleton|?%elem_of_singleton]
             |apply elem_of_union in A2 as [?%elem_of_singleton|?%elem_of_singleton]]; subst;
        eapply elem_of_dom_2; eauto. }
    assert (y1 = h a1) as Ey1 by (apply R1; by left).
    assert (y2 = h a2) as Ey2 by (apply R2; by left).
    assert (a1 ≠ a2) as Na12.
    { intros <-. apply No. assert (o1 ∈ ({[a1]} ∪ {[a1]} : gset cend)) as B1 by (rewrite Eos; set_solver).
      assert (o2 ∈ ({[a1]} ∪ {[a1]} : gset cend)) as B2 by (rewrite Eos; set_solver). set_solver. }
    (* the types: a1 at A1 and point z, a2 at A2 and point z‾ *)
    assert (∃ A1 A2 z, Σ !! a1 = Some (A1, z) ∧ Σ !! a2 = Some (A2, z‾) ∧ sdual A1 A2) as (A1 & A2 & z & La1 & La2 & Hs12).
    { assert ((a1 = o1 ∧ a2 = o2) ∨ (a1 = o2 ∧ a2 = o1)) as [[-> ->]|[-> ->]].
      { assert (a1 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as A1 by (rewrite <-Eos; set_solver).
        apply elem_of_union in A1 as [A1|A1]; apply elem_of_singleton in A1 as ->; [left|right]; split; [done| |done|].
        - assert (a2 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as A2 by (rewrite <-Eos; set_solver). set_solver.
        - assert (a2 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as A2 by (rewrite <-Eos; set_solver). set_solver. }
      - by exists S1, S2, x0.
      - exists S2, S1, x0‾. rewrite pt_dual_dual. split_and!; [done|done|by apply sdual_sym]. }
    assert (delete o1 (delete o2 Σ) = delete a1 (delete a2 Σ)) as EΣ'.
    { assert ((a1 = o1 ∧ a2 = o2) ∨ (a1 = o2 ∧ a2 = o1)) as [[-> ->]|[-> ->]]; [|done|apply delete_delete].
      assert (a1 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as B1 by (rewrite <-Eos; set_solver).
      assert (a2 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as B2 by (rewrite <-Eos; set_solver).
      set_solver. }
    rewrite EΣ' in EΞ'. set (Σ' := delete a1 (delete a2 Σ)) in *.
    (* the partner ob of a1 in D *)
    destruct (Hdp y1 Hy1D) as (B1 & u & B2 & K1 & K2 & HsB).
    rewrite Ey1 in K1. apply (kren_lookup_held h Σ a1) in K1; [|apply Hk|done]. rewrite La1 in K1. injection K1 as <- <-.
    destruct (kren_lookup_inv _ _ _ _ K2) as (ob & Eob & Lob).
    assert (ob ∈ dom Σ) as Hob by (by eapply elem_of_dom_2).
    assert (∀ x, x ∈ dom Σ' ↔ x ∈ dom Σ ∧ x ≠ a1 ∧ x ≠ a2) as HdΣ'.
    { intros x. unfold Σ'. rewrite !dom_delete_L. set_solver. }
    assert (∀ x v, Σ' !! x = Some v → Σ !! x = Some v) as HΣ'.
    { intros x v Hv. unfold Σ' in Hv. apply lookup_delete_Some in Hv as [_ Hv]. by apply lookup_delete_Some in Hv as [_ Hv]. }
    assert (∀ x, x ≠ a1 → x ≠ a2 → Σ' !! x = Σ !! x) as HΣ''.
    { intros x N1 N2. unfold Σ'. by rewrite !lookup_delete_ne. }
    set (C := Cp).
    assert (∀ x, (x ∈ dom Σ' ∨ ech x ∈ C) → pheld Σ p x) as Hph'.
    { intros x [Hx|Hx]; [left; by apply HdΣ'|by right]. }
    assert (∀ x, (x ∈ dom Σ' ∨ ech x ∈ C) → h x ≠ y1 ∧ h x ≠ y2) as FA.
    { intros x Hx. split; intros E.
      - assert (x = a1) as -> by (apply hinj; [by apply Hph'|by left|by rewrite E]).
        destruct Hx as [Hx|Hx]; [by apply HdΣ' in Hx as (_ & ? & _)|done].
      - assert (x = a2) as -> by (apply hinj; [by apply Hph'|by left|by rewrite E]).
        destruct Hx as [Hx|Hx]; [by apply HdΣ' in Hx as (_ & _ & ?)|done]. }
    assert (y2 ≠ y1) as Ny21.
    { intros E. apply Na12. apply hinj; [by left|by left|by rewrite <-Ey1, <-Ey2]. }
    assert (ech y1 ∉ (set_map (gch h) C : gset chan)) as Hy1C.
    { intros Hin. by apply (HDc (ech y1)). }
    assert (pfree Σ') as Hpf'.
    { intros x Hx Hx'. apply HdΣ' in Hx as [Hx _]. apply HdΣ' in Hx' as [Hx' _]. by apply (Hpf x). }
    set (D' := D ∖ {[ech y1]}).
    assert (fside D' Σ' T (C, soup (<[i := f]> M))) as Hs'.
    { split; [|exact (conj (proj1 (proj2 Hs)) Hpf')]. simpl. intros c Hc Hc'. apply (HC1 c Hc).
      apply chans_of_elem in Hc' as (x & Hx & <-). apply elem_of_chans_of. by apply HdΣ'. }
    assert (set_map (gch h) C ∪ D' = Cq ∖ {[ech y1]}) as ECh.
    { rewrite Eq1. unfold D'. set_solver. }
    assert (∀ x, x ∈ dom Σ' → ech (h x) = ech y1 → x = ob) as Hony1.
    { intros x Hx E. apply ech_eq in E as [E|E].
      - exfalso. apply (proj1 (FA x (or_introl Hx))). by symmetry.
      - apply hinj; [by apply Hph'; left|by left|]. by rewrite <-Eob, E, edual_edual. }
    assert (∀ x y, (x ∈ dom Σ' ∨ ech x ∈ C) → (y ∈ dom Σ' ∨ ech y ∈ C) →
      h y = edual (h x) → ech (h x) ∈ D → y = edual x ∨ ech (h x) ∈ D') as Hpart'.
    { intros x y Hx Hy E HD. destruct (decide (ech (h x) = ech y1)) as [E1|E1]; [|right; unfold D'; set_solver].
      exfalso. apply ech_eq in E1 as [E1|E1]; [apply (proj1 (FA x Hx)); by symmetry|].
      apply (proj1 (FA y Hy)). rewrite E. by symmetry. }
    assert (kinj h Σ') as Hk'.
    { apply (kinj_sub h Σ); [|apply Hk]. intros x Hx. by apply HdΣ' in Hx as [? _]. }
    assert (a1 ∈ dom Ξ ∧ a2 ∈ dom Ξ) as [Ha1Ξ Ha2Ξ].
    { rewrite dom_mproj in Ha1, Ha2. apply dom_hifc in Ha1 as [_ ?], Ha2 as [_ ?]. done. }
    assert (edual a1 ∉ dom Ξ) as Nda1.
    { intros Hd1. apply (Hpf a1 Ha1). rewrite dom_mproj. apply dom_hifc. split; [by rewrite ech_edual|done]. }
    assert (∀ N, cm = Some N → hghost ∅ (delete a1 (delete a2 Ξ)) Ξ' ∧ hlinkok i y1 y2 (gren h Ξ)) as HSN.
    { intros N HN. rewrite HN in Hcn. destruct (off_link_hnx Cp i a1 a2 Ξ' Hcn) as (? & ? & _). by rewrite Ey1, Ey2. }
    assert (({[y1]} ∪ {[y2]} : gset cend) = {[h a1]} ∪ {[h a2]}) as Eyh by (by rewrite Ey1, Ey2).
    assert (ech y2 ∉ (set_map (gch h) Cp : gset chan)) as Ny2g.
    { intros (c & Ec & Hc)%elem_of_map. apply Na2. rewrite Ey2 in Ec.
      by rewrite (hd_chan a2 c (or_introl Ha2) Hc Ec). }
    assert (∀ he he', gren h Ξ !! y1 = Some he → gren h Ξ !! edual y1 = Some he' → he'.2.1.2 = he.2.1.2‾) as Hpt.
    { intros he he' G1 G2. rewrite Ey1 in G1. rewrite Eob in G2.
      apply (gren_lookup_held h Ξ) in G1; [|apply HkΞ|done]. apply (gren_lookup_held h Ξ) in G2; [|apply HkΞ|].
      2:{ rewrite dom_mproj in Hob. by apply dom_hifc in Hob as [_ ?]. }
      apply lookup_mproj_Some in La1 as [gm1 La1]. apply lookup_hifc_Some in La1 as [_ [g1 La1]].
      apply lookup_mproj_Some in Lob as [gm2 Lob]. apply lookup_hifc_Some in Lob as [_ [g2 Lob]].
      rewrite G1 in La1. rewrite G2 in Lob. injection La1 as ->. injection Lob as ->. done. }
    destruct (decide (y2 = edual y1)) as [Eyy|Nyy].
    - (* the link of the two ends of the pair *)
      assert (a2 = ob) as Eab by (apply hinj; [by left|by left|by rewrite <-Ey2, Eyy, Eob]).
      assert (∀ o, csub y1 y2 o = o) as Cid.
      { intros o. rewrite Eyy. unfold csub. repeat case_decide; subst; rewrite ?edual_edual; done. }
      assert (sdrop D' (kren h Σ') = Σq) as EΣq.
      { apply map_eq. intros o'. apply option_eq. intros v. rewrite !sdrop_lookup. split.
        - intros [L N]. destruct (kren_lookup_inv _ _ _ _ L) as (x & -> & Hx).
          assert (ech (h x) ≠ ech y1) as Nx.
          { intros E. pose proof (Hony1 x (elem_of_dom_2 _ _ _ Hx) E) as ->.
            apply elem_of_dom_2 in Hx. apply HdΣ' in Hx as (_ & _ & Hx). apply Hx. by symmetry. }
          split; [apply kren_lookup; [apply Hk|by apply HΣ']|unfold D' in N; set_solver].
        - intros [L N]. destruct (kren_lookup_inv _ _ _ _ L) as (x & -> & Hx).
          assert (x ≠ a1) as Nx1 by (intros ->; apply N; by rewrite <-Ey1).
          assert (x ≠ a2) as Nx2 by (intros ->; apply N; by rewrite <-Ey2, Eyy, ech_edual).
          split; [apply kren_lookup; [done|by rewrite HΣ''] |unfold D'; set_solver]. }
      assert (qfuse h D' Σ' (Cp, <[i := f]> M) (Cq ∖ {[ech y1]}, emap (csub y1 y2) <$> <[i := f']> M')) as Hf'.
      { split_and!.
        + split_and!.
          * apply Hd.
          * intros x1 x2 H1 H2 E. apply hinj; [by apply Hph'|by apply Hph'|done].
          * intros x1 x2 H1 H2 E. destruct (hpart x1 x2 (Hph' x1 H1) (Hph' x2 H2) E) as [?|HD]; [by left|].
            by apply Hpart'.
          * intros c Hc1 Hc2. apply (HDc c); [unfold D' in Hc1; set_solver|done].
          * intros o Ho. destruct (Hdp o) as (S & x & S' & K3 & K4 & Hs3); [unfold D' in Ho; set_solver|].
            exists S, x, S'. split_and!; [| |done].
            -- destruct (kren_lookup_inv _ _ _ _ K3) as (w & -> & Hw).
               assert (w ≠ a1) as N1 by (intros ->; unfold D' in Ho; rewrite <-Ey1 in Ho; set_solver).
               assert (w ≠ a2) as N2 by (intros ->; unfold D' in Ho; rewrite <-Ey2, Eyy, ech_edual in Ho; set_solver).
               apply kren_lookup; [done|by rewrite HΣ''].
            -- destruct (kren_lookup_inv _ _ _ _ K4) as (w & Ew & Hw). rewrite Ew.
               assert (w ≠ a1) as N1 by (intros ->; unfold D' in Ho; rewrite <-ech_edual, Ew, <-Ey1 in Ho; set_solver).
               assert (w ≠ a2) as N2 by (intros ->; unfold D' in Ho; rewrite <-ech_edual, Ew, <-Ey2, Eyy, ech_edual in Ho; set_solver).
               apply kren_lookup; [done|by rewrite HΣ''].
        + simpl. by rewrite <-ECh.
        + rewrite (map_fmap_ext (emap (csub y1 y2)) id); [rewrite map_fmap_id|].
          * apply (mrel_mono_in R); [|by apply mrel_insert; [apply Hr|]]. intros e0 o o' _ _ Hoo' Ho. apply Hoo'.
            destruct Ho as [Ho|[Ho|Ho]]; [left; by apply HdΣ'|right; left; by apply HdΣ'|by right; right].
          * intros j0 e0 _. simpl. rewrite <-(emap_id e0) at 2. apply emap_ext. intros o. apply Cid. }
      apply (tau_link_fin i f f' y1 y2 h D' Ξ' Σ' Hy1D eq_refl Ny2g Hpt A EΞ' Hs' Hf');
        [intros _; rewrite EΣq; apply senv_eqv_refl|].
      intros N HN. destruct (HSN N HN) as [Hg Hlk]. exists (delete a1 (delete a2 Ξ)). split_and!; [done| |exact Hg].
      apply off_link_gren; [done|done|done|done|done|]. intros o _ _ _. by rewrite Cid.
    - (* the channel of y2 takes the place of that of y1 opposite ob *)
      assert (ech y2 ≠ ech y1) as Nc.
      { intros E. apply ech_eq in E as [E|E]; [by apply Ny21|]. apply Nyy. by rewrite E, edual_edual. }
      assert (ob ≠ a1) as Nob1 by (intros ->; apply (edual_ne y1); by rewrite Eob, Ey1).
      assert (ob ≠ a2) as Nob2 by (intros ->; apply Nyy; by rewrite Eob, Ey2).
      assert (ob ∈ dom Σ') as Hob' by (apply HdΣ'; auto).
      set (h' := csub y1 y2 ∘ h).
      assert (h' ob = y2) as Hob2 by (unfold h'; simpl; rewrite <-Eob; unfold csub; by rewrite decide_True).
      assert (∀ x, ech (h x) ≠ ech y1 → h' x = h x) as Hh'.
      { intros x E. unfold h'. simpl. by rewrite csub_ne. }
      assert (∀ x, (x ∈ dom Σ' ∨ ech x ∈ C) → x ≠ ob → ech (h x) ≠ ech y1) as Hny1.
      { intros x Hx Nx E. apply ech_eq in E as [E|E]; [apply (proj1 (FA x Hx)); by symmetry|].
        apply Nx. apply hinj; [by apply Hph'|by left|]. by rewrite <-Eob, E, edual_edual. }
      assert (∀ x, (x ∈ dom Σ' ∨ ech x ∈ C) → h x = edual y2 → ech y2 ∈ D) as Hy2D.
      { intros x Hx E. rewrite Ey2 in E. destruct (hpart a2 x (or_introl Ha2) (Hph' x Hx) E) as [->|HD].
        - exfalso. destruct Hx as [Hx|Hx].
          + apply HdΣ' in Hx as [Hx _]. by apply (Hpf a2).
          + apply Na2. by rewrite <-ech_edual.
        - by rewrite Ey2. }
      assert (∀ x1 x2, (x1 ∈ dom Σ' ∨ ech x1 ∈ C) → (x2 ∈ dom Σ' ∨ ech x2 ∈ C) → h' x1 = h' x2 → x1 = x2) as Hinj'.
      { intros x1 x2 H1 H2 E. unfold h' in E. simpl in E.
        destruct (csub_collapse y1 y2 _ _ E) as [E'|[E'|[E'|[E'|E']]]].
        - apply hinj; [by apply Hph'|by apply Hph'|done].
        - by destruct (proj1 (FA x1 H1)).
        - by destruct (proj2 (FA x1 H1)).
        - by destruct (proj1 (FA x2 H2)).
        - by destruct (proj2 (FA x2 H2)). }
      assert (kinj h' Σ') as Hk''.
      { intros x1 x2 v1 v2 K1' K2' E. apply Hinj'; [left; by eapply elem_of_dom_2|left; by eapply elem_of_dom_2|done]. }
      assert (ech y2 ∈ D → ech y2 ∈ D') as Hy2D' by (intros HD; unfold D'; set_solver).
      assert (fuse_ok h' D' Σ' (C, ∅)) as Hok'.
      { split_and!.
        - intros o. unfold h'. simpl. by rewrite Hd, csub_dcomm_all.
        - intros x1 x2 H1 H2 E. by apply Hinj'.
        - intros x1 x2 H1 H2 E. unfold h' in E. simpl in E. rewrite <-csub_dcomm_all in E.
          destruct (csub_collapse y1 y2 _ _ E) as [E'|[E'|[E'|[E'|E']]]].
          + destruct (hpart x1 x2 (Hph' x1 H1) (Hph' x2 H2) E') as [?|HD]; [by left|right].
            destruct (decide (x1 = ob)) as [->|Nx].
            * exfalso. apply (proj1 (FA x2 H2)). by rewrite E', <-Eob, edual_edual.
            * rewrite Hh' by (by apply Hny1). unfold D'. apply elem_of_difference. split; [done|].
              rewrite elem_of_singleton. by apply Hny1.
          + by destruct (proj1 (FA x2 H2)).
          + by destruct (proj2 (FA x2 H2)).
          + assert (x1 = ob) as -> by (apply hinj; [by apply Hph'|by left|by rewrite <-Eob, <-E', edual_edual]).
            right. rewrite Hob2. apply Hy2D'.
            destruct (csub_cases' y1 y2 (h x2)) as [(A1' & A2')|[(A1' & A2')|(A1' & A2' & A3')]].
            * exfalso. rewrite A2', <-Eob, edual_edual in E. unfold csub in E.
              rewrite decide_False in E by (intros HH; apply (edual_ne y1); by symmetry).
              rewrite decide_True in E by done. by apply (edual_ne y2).
            * by destruct (proj1 (FA x2 H2)).
            * apply (Hy2D x2 H2). rewrite <-A3', E, <-Eob, edual_edual. unfold csub.
              rewrite decide_False by (intros HH; apply (edual_ne y1); by symmetry). by rewrite decide_True.
          + right. assert (h x1 = edual y2) as Ex1 by (by rewrite <-E', edual_edual).
            assert (x1 ≠ ob) as Nx.
            { intros ->. apply Ny21. apply edual_inj. by rewrite <-Ex1, <-Eob. }
            rewrite Hh' by (by apply Hny1). rewrite Ex1, ech_edual. by apply Hy2D', (Hy2D x1).
        - intros c Hc1 Hc2. simpl in Hc2. apply elem_of_map in Hc2 as (x & -> & Hx).
          assert (gch h' x = gch h x) as Eg.
          { unfold gch. rewrite Hh'; [done|]. rewrite gch_ech. intros E. apply Hy1C. rewrite <-E. by apply elem_of_map_2. }
          rewrite Eg in Hc1. apply (HDc (gch h x)); [unfold D' in Hc1; set_solver|by apply elem_of_map_2].
        - intros o Ho. assert (ech o ∈ D ∧ ech o ≠ ech y1) as [HoD Hoy1] by (unfold D' in Ho; set_solver).
          assert (∀ w v, Σ' !! w = Some v → kren h' Σ' !! h' w = Some v) as Hmv by (intros; by apply kren_lookup).
          destruct (decide (ech o = ech y2)) as [Eo|Eo].
          + (* the pair of y2: ob and the partner of a2 *)
            destruct (Hdp y2) as (A2' & z2 & C2 & K5 & K6 & Hs5); [by rewrite <-Eo|].
            rewrite Ey2 in K5. apply (kren_lookup_held h Σ a2) in K5; [|apply Hk|done].
            rewrite La2 in K5. injection K5 as <- <-.
            destruct (kren_lookup_inv _ _ _ _ K6) as (a2' & Ea2' & La2').
            assert (a2' ≠ a1) as N1.
            { intros ->. apply Nc. by rewrite Ey1, <-Ea2', ech_edual. }
            assert (a2' ≠ a2) as N2 by (intros ->; apply (edual_ne y2); by rewrite Ea2', Ey2).
            assert (Σ' !! a2' = Some (C2, z‾‾)) as La2'' by (rewrite HΣ''; done).
            assert (Σ' !! ob = Some (B2, z‾)) as Lob' by (rewrite HΣ''; done).
            assert (h' a2' = edual y2) as Ha2'.
            { rewrite Hh'; [done|]. rewrite <-Ea2', ech_edual. done. }
            assert (sdual B2 C2) as HBC.
            { unfold sdual in *. eapply seqv_trans; [exact Hs5|]. apply seqv_sym.
              eapply seqv_trans; [apply seqv_dual'; exact HsB|]. rewrite dual_involutive.
              eapply seqv_trans; [|apply seqv_dual'; apply seqv_sym; exact Hs12]. rewrite dual_involutive. apply seqv_refl. }
            symmetry in Eo. apply ech_eq in Eo as [-> | ->].
            * exists B2, z‾, C2. split_and!; [rewrite <-Hob2; by apply Hmv| |done].
              rewrite <-Ha2', pt_dual_dual. rewrite pt_dual_dual in La2''. by apply Hmv.
            * exists C2, z, B2. rewrite edual_edual. split_and!.
              -- rewrite <-Ha2'. rewrite pt_dual_dual in La2''. by apply Hmv.
              -- rewrite <-Hob2. by apply Hmv.
              -- by apply sdual_sym.
          + destruct (Hdp o HoD) as (S & x & S' & K3 & K4 & Hs3). exists S, x, S'.
            destruct (kren_lookup_inv _ _ _ _ K3) as (w1 & -> & Hw1).
            destruct (kren_lookup_inv _ _ _ _ K4) as (w2 & Ew2 & Hw2).
            assert (∀ w, ech (h w) ≠ ech y1 → ech (h w) ≠ ech y2 → w ≠ a1 ∧ w ≠ a2 ∧ w ≠ ob) as Hw.
            { intros w E1 E2. split_and!; intros ->; [apply E1; by rewrite <-Ey1|apply E2; by rewrite <-Ey2
                |apply E1; by rewrite <-Eob, ech_edual]. }
            destruct (Hw w1) as (W11 & W12 & _); [done|done|].
            destruct (Hw w2) as (W21 & W22 & _); [rewrite <-Ew2, ech_edual; done|rewrite <-Ew2, ech_edual; done|].
            split_and!; [| |done].
            * rewrite <-(Hh' w1) by done. apply Hmv. by rewrite HΣ''.
            * rewrite Ew2, <-(Hh' w2) by (rewrite <-Ew2, ech_edual; done). apply Hmv. by rewrite HΣ''. }
      (* the interface up to ≈ *)
      assert (senv_eqv (sdrop D' (kren h' Σ')) Σq) as HΣq.
      { apply senv_eqv_entries.
        - intros o' v Hv. apply sdrop_lookup in Hv as [L N]. destruct (kren_lookup_inv _ _ _ _ L) as (w & -> & Hw).
          destruct (decide (w = ob)) as [->|Nw].
          + rewrite Hob2 in N |- *. rewrite HΣ'' in Hw by done. rewrite Lob in Hw. injection Hw as <-.
            exists (A2, z‾). split; [|split; [done|]].
            * rewrite Ey2. apply lookupq; [done|]. rewrite <-Ey2. intros HD. apply N. by apply Hy2D'.
            * simpl. unfold sdual in *. eapply seqv_trans; [exact HsB|]. by apply seqv_sym.
          + assert (ech (h w) ≠ ech y1) as Nw1 by (apply Hny1; [left; by eapply elem_of_dom_2|done]).
            rewrite Hh' in N |- * by done. exists v. split; [|split; [done|apply seqv_refl]].
            apply lookupq; [by apply HΣ'|]. intros HD. apply N. unfold D'. set_solver.
        - intros o' Ho'. apply elem_of_dom in Ho' as [v Hv]. destruct (lookupq_inv _ _ Hv) as (w & -> & Hw & N).
          assert (w ≠ a1) as Nw1 by (intros ->; apply N; by rewrite <-Ey1).
          apply elem_of_dom. destruct (decide (w = a2)) as [->|Nw2].
          + rewrite <-Ey2. exists (B2, z‾). apply sdrop_lookup. split.
            * rewrite <-Hob2. apply kren_lookup; [done|]. by rewrite HΣ''.
            * rewrite <-Ey2 in N. unfold D'. set_solver.
          + assert (ech (h w) ≠ ech y1) as Nw by (intros E; apply N; by rewrite E).
            exists v. apply sdrop_lookup. split.
            * rewrite <-(Hh' w) by done. apply kren_lookup; [done|]. by rewrite HΣ''.
            * unfold D'. set_solver. }
      assert (qfuse h' D' Σ' (Cp, <[i := f]> M) (Cq ∖ {[ech y1]}, emap (csub y1 y2) <$> <[i := f']> M')) as Hf'.
      { split_and!.
        + eapply fuse_ok_proc; [|exact Hok']. done.
        + simpl. rewrite <-ECh. f_equal. apply set_eq. intros c. rewrite !elem_of_map. split; intros (x & -> & Hx);
            exists x; (split; [|done]); unfold gch; rewrite Hh'; try done; rewrite gch_ech; intros E;
            apply Hy1C; rewrite <-E; by apply elem_of_map_2.
        + rewrite <-(fmap_emap_id (<[i := f]> M)).
          apply (mrel_emap2 R); [|by apply mrel_insert; [apply Hr|]]. intros e0 o o' _ _ Hoo' Ho. simpl.
          rewrite (Hoo'); [done|]. destruct Ho as [Ho|[Ho|Ho]]; [left; by apply HdΣ'|right; left; by apply HdΣ'|by right; right]. }
      apply (tau_link_fin i f f' y1 y2 h' D' Ξ' Σ' Hy1D eq_refl Ny2g Hpt A EΞ' Hs' Hf');
        [intros _; exact HΣq|].
      intros N HN. destruct (HSN N HN) as [Hg Hlk]. exists (delete a1 (delete a2 Ξ)). split_and!; [done| |exact Hg].
      apply off_link_gren; [done|done|done|done|done|]. intros o _ _ _. done.
  Qed.
  Local Lemma upair_cases (y1 y2 z1 z2 : cend) : ({[y1]} ∪ {[y2]} : gset cend) = {[z1]} ∪ {[z2]} →
    (y1 = z1 ∧ y2 = z2) ∨ (y1 = z2 ∧ y2 = z1).
  Proof.
    intros E. assert (y1 ∈ ({[z1]} ∪ {[z2]} : gset cend)) as A1 by (rewrite <-E; set_solver).
    assert (y2 ∈ ({[z1]} ∪ {[z2]} : gset cend)) as A2 by (rewrite <-E; set_solver).
    assert (z1 ∈ ({[y1]} ∪ {[y2]} : gset cend)) as B1 by (rewrite E; set_solver).
    assert (z2 ∈ ({[y1]} ∪ {[y2]} : gset cend)) as B2 by (rewrite E; set_solver).
    set_solver.
  Qed.

  (** An offer of p on an end it does not hold contradicts its clauses. *)
  Local Lemma offer_held i σ pc' o : istep (Cp, M) (EvOffer i σ) pc' → ssubj σ = Some o →
    o ∈ dom Σ.
  Proof.
    intros Hst Ho.
    destruct (proj2 (proj2 HCs) (Cp, M) i σ pc' o eq_refl Hst Ho) as (S0 & x & L & _).
    by eapply elem_of_dom_2.
  Qed.

  Local Lemma tau_link i e' f' y1 y2 : M' !! i = Some e' →
    tstep e' (LSess (SLink ({[y1]} ∪ {[y2]}))) f' → ech y1 ∈ Cq →
    TAUq (EvSolo i (LSess (SLink ({[y1]} ∪ {[y2]}))) (PickLink y1 y2)) (Cq ∖ {[ech y1]}, emap (csub y1 y2) <$> <[i := f']> M').
  Proof.
    intros Hi Hs' Hy1. destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hc).
    destruct (thread_back R e e' _ f' Hc Hs') as (a & a' & Ha & Ha' & Har & Ho').
    destruct a'; simpl in Ho'; try done. destruct a; simpl in Har; try done. destruct Har as [Rb1 Rb2].
    rename o1 into z1, o2 into z2, o0 into b1, o3 into b2.
    assert (∃ a1 a2, R a1 y1 ∧ R a2 y2 ∧ ({[a1]} ∪ {[a2]} : gset cend) = {[b1]} ∪ {[b2]}) as (a1 & a2 & R1 & R2 & Eab).
    { destruct (upair_cases y1 y2 z1 z2 Ho') as [[-> ->]|[-> ->]]; [by exists b1, b2|].
      exists b2, b1. split_and!; [done|done|set_solver]. }
    destruct (thread_fwd R e e' (ALink b1 b2) (LSess (SLink ({[a1]} ∪ {[a2]}))) (LSess (SLink ({[y1]} ∪ {[y2]}))) f' Hc Ha)
      as (f & Hs0 & Hcf); [simpl; by rewrite Eab|done|done|].
    destruct (decide (ech a1 ∈ Cp)) as [Ha1|Na1].
    { apply (tau_link_p i e f f' y1 y2 a1 a2 a1 a2); try done.
      all: first [by left | intros HD; exfalso; apply (notD a1 Ha1); by rewrite <-(R1 (or_intror (or_intror Ha1)))]. }
    destruct (decide (ech a2 ∈ Cp)) as [Ha2|Na2].
    { apply (tau_link_p i e f f' y1 y2 a1 a2 a2 a1); try done.
      all: first [by rewrite (comm_L (∪)) | by right]. }
    destruct (decide (ech y1 ∈ D)) as [HyD|NyD]; [by eapply tau_link_off|].
    exfalso.
    assert (subjs (SLink ({[a1]} ∪ {[a2]})) ## Cp) as Hsj.
    { simpl. rewrite set_map_union_L, !set_map_singleton_L. set_solver. }
    pose proof (p_act_session Cp M i e (SLink ({[a1]} ∪ {[a2]})) f He Hs0 Hsj) as Hst.
    pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H7 & _).
    destruct (H7 _ _ _ Hst) as (o1 & o2 & S1 & S2 & x0 & fm1 & fm2 & Ξ' & Eos & No & L1m & L2m & _).
    assert (Σ !! o1 = Some (S1, x0)) as L1 by (apply lookup_mproj_Some; eauto).
    assert (Σ !! o2 = Some (S2, x0‾)) as L2 by (apply lookup_mproj_Some; eauto).
    assert (a1 ∈ dom Σ) as Ha1.
    { assert (a1 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as A1 by (rewrite <-Eos; set_solver).
      apply elem_of_union in A1 as [?%elem_of_singleton|?%elem_of_singleton]; subst; by eapply elem_of_dom_2. }
    assert (ech y1 ∈ (set_map (gch h) Cp : gset chan)) as Hg by (rewrite Eq1 in Hy1; set_solver).
    apply elem_of_map in Hg as (c & Hc1 & Hc2). rewrite (R1 (or_introl Ha1)) in Hc1.
    apply Na1. by rewrite (hd_chan a1 c (or_introl Ha1) Hc2 Hc1).
  Qed.

  (** ** Synchronizations *)

  (** The end a thread of p acts on is held, because an offer on an end
      p does not hold contradicts the clauses of p. *)
  Local Lemma subj_held i e σ e' o : M !! i = Some e → tstep e (LSess σ) e' →
    ssubj σ = Some o → ech o ∈ Cp ∨ o ∈ dom Σ.
  Proof.
    intros He Hst0 Ho. destruct (decide (ech o ∈ Cp)) as [|Hnp]; [by left|right].
    eapply (offer_held i σ); [|done]. eapply p_act_session; [done|exact Hst0|].
    destruct σ; simpl in *; try discriminate; injection Ho as ->; set_solver.
  Qed.

  Local Lemma hd_of o : ech o ∈ Cp ∨ o ∈ dom Σ → hd o.
  Proof. unfold hd. tauto. Qed.

  (** ** Offers of q on interface ends *)

  Local Lemma subj_iface i e σ e1 b y : M !! i = Some e → tstep e (LSess σ) e1 →
    ssubj σ = Some b → R b y → ech y ∉ Cq → b ∈ dom Σ ∧ y = h b ∧ ech b ∉ Cp ∧ ech (h b) ∉ D.
  Proof.
    intros He Hst Hb Rb Ny. pose proof (subj_held i e σ e1 b He Hst Hb) as Hh.
    assert (y = h b) as -> by (apply Rb, hd_of, Hh).
    assert (ech b ∉ Cp) as Nb.
    { intros Hp. apply Ny. rewrite Eq1, gch_ech. apply elem_of_union_l. by apply elem_of_map_2. }
    split_and!; [by destruct Hh|done|done|]. rewrite Eq1 in Ny. set_solver.
  Qed.

  Local Lemma kren_sdrop_delete b : b ∈ dom Σ → sdrop D (kren h (delete b Σ)) = delete (h b) Σq.
  Proof.
    intros Hb. rewrite kren_delete by (done || apply Hk). unfold sdrop. by rewrite map_filter_delete.
  Qed.

  Local Lemma kren_sdrop_insert b v : b ∈ dom Σ → ech (h b) ∉ D →
    sdrop D (kren h (<[b := v]> Σ)) = <[h b := v]> Σq.
  Proof.
    intros Hb HD. rewrite kren_insert.
    - unfold sdrop. rewrite map_filter_insert_True; [done|done].
    - apply (kinj_sub h Σ); [rewrite dom_insert_L; set_solver|apply Hk].
  Qed.


  (** A successor of p whose interface is Σ1 ⊆ Σ (up to entries off
      D), against the successor of q over the renamed channels. *)
  Local Lemma qfuse_env Σ1 (C1 C2 : gset chan) M0 M0' : dom Σ1 ⊆ dom Σ → C1 ⊆ Cp →
    (∀ o, o ∈ dom Σ → ech (h o) ∈ D → Σ1 !! o = Σ !! o) → mrel R M0 M0' → C2 = set_map (gch h) C1 ∪ D →
    qfuse h D Σ1 (C1, M0) (C2, M0') ∧ fside D Σ1 T (C1, soup M0).
  Proof.
    intros HdΣ HC' Hag Hr0 ->. assert (kinj h Σ1) as Hk1 by (by apply (kinj_sub h Σ); [|apply Hk]).
    assert (∀ o, pheld Σ1 (C1, soup M0) o → pheld Σ p o) as Hph.
    { intros o [Ho|Ho]; [left; set_solver|right; simpl in Ho; set_solver]. }
    split; [split_and!|].
    - destruct Hok as (A1 & A2 & A3 & A4 & A5). split_and!; [done| | |set_solver|].
      + intros o1 o2 H1 H2. apply A2; by apply Hph.
      + intros o1 o2 H1 H2. apply A3; by apply Hph.
      + intros o Ho. destruct (A5 o Ho) as (S & x & S' & K1 & K2 & Hs'). exists S, x, S'.
        destruct (kren_lookup_inv _ _ _ _ K1) as (u & -> & Hu).
        destruct (kren_lookup_inv _ _ _ _ K2) as (w & Ew & Hw).
        split_and!; [|rewrite Ew|done]; apply kren_lookup; try done.
        * rewrite Hag; [done|by eapply elem_of_dom_2|done].
        * rewrite Hag; [done|by eapply elem_of_dom_2|by rewrite <-Ew, ech_edual].
    - done.
    - apply (mrel_mono_in R); [|done]. intros e0 o o' _ _ Hoo' Ho. apply Hoo'.
      destruct Ho as [Ho|[Ho|Ho]]; [left; set_solver|right; left; set_solver|right; right; simpl in Ho; set_solver].
    - split.
      + simpl. intros c Hc Hc'. apply (HC1 c); [set_solver|]. apply chans_of_elem in Hc' as (o & Ho & <-).
        apply elem_of_chans_of. set_solver.
      + split; [apply HT|]. intros o Ho Ho'. apply (Hpf o); set_solver.
  Qed.

  Local Lemma kren_sdrop_delete_gen (Σ0 : senv) b : kinj h Σ0 → b ∈ dom Σ0 →
    sdrop D (kren h (delete b Σ0)) = delete (h b) (sdrop D (kren h Σ0)).
  Proof. intros Hk0 Hb. rewrite kren_delete by done. unfold sdrop. by rewrite map_filter_delete. Qed.

  (** The successor of q of an offer of p, through the interface Σ1 of
      p's successor. *)
  Local Lemma off_transfer c Ξ' Σ1 (C1 : gset chan) M0 M0' :
    mproj (hifc C1 Ξ') = Σ1 → dom Σ1 ⊆ dom Σ → C1 ⊆ Cp →
    (∀ o, o ∈ dom Σ → ech (h o) ∈ D → Σ1 !! o = Σ !! o) → mrel R M0 M0' →
    mat_cost_P n c (Pm κ cm) Xs W1 Ξ' T (C1, M0) → (∀ N, cm = Some N → hshD h D Ξ Ξ') →
    mproj (hifc (set_map (gch h) C1 ∪ D) (hforget D (gren h Ξ'))) = sdrop D (kren h Σ1) ∧
    mat_cost_P n c (Pm κ cm) Xt W1 (hforget D (gren h Ξ')) T (set_map (gch h) C1 ∪ D, M0').
  Proof.
    intros EΞ' H1 H2 H3 Hr0 A Hsh.
    destruct (qfuse_env Σ1 C1 (set_map (gch h) C1 ∪ D) M0 M0') as [Hf' Hs']; [done|done|done|done|done|].
    split.
    - rewrite hifc_hforget by apply union_subseteq_r. rewrite (mproj_hifc_fused h D (C1, M0) Ξ' (set_map (gch h) C1 ∪ D)); [simpl; by rewrite EΞ'|simpl; rewrite EΞ'; by destruct Hf'|done].
    - eapply (at_cost_transfer κ cm n Xs Xt _ _ Ξ' _ _ _ h D); [done|done| | | |apply hcrel_refl|exact A].
      + simpl. by rewrite EΞ'.
      + simpl. by rewrite EΞ'.
      + apply hfz_of. intros N HN. apply (hdpairs_shD h D Ξ); [exact (Hsh N HN)|exact (HzN N HN)].
  Qed.

  Local Lemma off_close i y e' e1' : M' !! i = Some e' →
    tstep e' (LSess (SClose y)) e1' → ech y ∉ Cq →
    mq_close κ cm n (Pm κ cm) Xt W1 Ξq T (Cq, M') i y (Cq ∖ ∅, <[i := e1']> M').
  Proof.
    intros Hi Hs' Ny. destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hc).
    destruct (thread_back R e e' _ e1' Hc Hs') as (a & a' & Ha & Ha' & Har & Ho').
    destruct a'; simpl in Ho'; try done. subst. destruct a as [| | | | | |b| | | |od8]; simpl in Har; try done.
    destruct (thread_fwd R e e' (AClose b) (LSess (SClose b)) (LSess (SClose y)) e1' Hc Ha) as (e1 & Hs1 & Hc1); [done|done|done|].
    destruct (subj_iface i e _ e1 b y He Hs1 eq_refl Har Ny) as (Hb & -> & Nb & ND).
    assert (istep (Cp, M) (EvOffer i (SClose b)) (Cp ∖ ∅, <[i := e1]> M)) as Hst.
    { eapply p_act_session; [done|done|]. simpl. set_solver. }
    pose proof HC as (_ & _ & _ & _ & _ & _ & H4 & _).
    destruct (H4 _ _ _ Hst) as (S0 & x & fm & Ξ' & Lb & U & EΞ' & Hcn & A).
    simpl in EΞ', A. rewrite ?difference_empty_L in EΞ', A.
    destruct (off_transfer (c_give κ) Ξ' (delete b Σ) Cp (<[i := e1]> M) (<[i := e1']> M')) as [Eq' A']; try done.
    { rewrite dom_delete_L. set_solver. }
    { intros o Ho HD. rewrite lookup_delete_ne; [done|]. by intros ->. }
    { by apply mrel_insert; [apply Hr|]. }
    { intros N HN. rewrite HN in Hcn. destruct Hcn as (Ξ0 & (Ξ1 & _ & HL1 & ->) & Hg9).
      refine (hshD_hghost h D ∅ Ξ _ Ξ' _ _ Hg9); [intros o9 Ho9; exfalso; revert Ho9; apply not_elem_of_empty|]. apply hshD_delete, (hshD_hlow _ _ _ _ _ _ HL1). }
    rewrite <-Eq1 in Eq', A'. rewrite ?difference_empty_L.
    exists S0, x, fm, (hforget D (gren h Ξ')). split_and!.
    - simpl. rewrite EΨq0. by apply lookupΨq.
    - done.
    - simpl. rewrite Eq', EΣq0. by apply kren_sdrop_delete.
    - revert Hcn. apply cnt_map. intros N Hnx. exact (hnext_foclose Cp _ D h i b Ξ Ξ' (pheld Σ p) hinj HPh Hd Hchp HCpq HDc ND Hnx).
    - exact A'.
  Qed.

  Local Lemma off_sel i y k e' e1' : M' !! i = Some e' →
    tstep e' (LSess (SSel y k)) e1' → ech y ∉ Cq →
    mq_select κ cm n (Pm κ cm) Xt W1 Ξq T (Cq, M') i y k (Cq ∖ ∅, <[i := e1']> M').
  Proof.
    intros Hi Hs' Ny. destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hc).
    destruct (thread_back R e e' _ e1' Hc Hs') as (a & a' & Ha & Ha' & Har & Ho').
    destruct a'; simpl in Ho'; try done. destruct Ho' as [-> ->].
    destruct a as [| | | | | | | |b k0| |od8]; simpl in Har; try done. destruct Har as [Rb ->].
    destruct (thread_fwd R e e' (ASel b k) (LSess (SSel b k)) (LSess (SSel y k)) e1' Hc Ha) as (e1 & Hs1 & Hc1); [done|done|done|].
    destruct (subj_iface i e _ e1 b y He Hs1 eq_refl Rb Ny) as (Hb & -> & Nb & ND).
    assert (istep (Cp, M) (EvOffer i (SSel b k)) (Cp ∖ ∅, <[i := e1]> M)) as Hst.
    { eapply p_act_session; [done|done|]. simpl. set_solver. }
    pose proof HC as (_ & _ & _ & _ & _ & _ & _ & H5 & _).
    destruct (H5 _ _ _ _ Hst) as (S0 & x & fm & S1 & S2 & Ξ' & Lb & U & EΞ' & Hcn & A).
    simpl in EΞ', A. rewrite ?difference_empty_L in EΞ', A.
    destruct (off_transfer (c_give κ) Ξ' (<[b := (bsel k S1 S2, sel_pt x k)]> Σ) Cp (<[i := e1]> M) (<[i := e1']> M'))
      as [Eq' A']; try done.
    { rewrite dom_insert_L. set_solver. }
    { intros o Ho HD. rewrite lookup_insert_ne; [done|]. by intros ->. }
    { by apply mrel_insert; [apply Hr|]. }
    { intros N HN. rewrite HN in Hcn. destruct Hcn as (Ξ0 & (? & ? & ? & ? & ? & ? & Ξ1 & _ & _ & HL1 & ->) & Hg9).
      refine (hshD_hghost h D ∅ Ξ _ Ξ' _ _ Hg9); [intros o9 Ho9; exfalso; revert Ho9; apply not_elem_of_empty|]. apply hshD_insert; [done|]. apply (hshD_hlow _ _ _ _ _ _ HL1). }
    rewrite <-Eq1 in Eq', A'. rewrite ?difference_empty_L.
    exists S0, x, fm, S1, S2, (hforget D (gren h Ξ')). split_and!.
    - simpl. rewrite EΨq0. by apply lookupΨq.
    - done.
    - simpl. rewrite Eq', EΣq0. by apply kren_sdrop_insert.
    - revert Hcn. apply cnt_map. intros N Hnx. exact (hnext_fosel Cp _ D h i b k Ξ Ξ' (pheld Σ p) hinj HPh Hd Hchp HCpq HDc ND Hnx).
    - exact A'.
  Qed.

  Local Lemma off_bra i y k e' e1' : M' !! i = Some e' →
    tstep e' (LSess (SBra y k)) e1' → ech y ∉ Cq →
    mq_branch κ cm n (Pm κ cm) Xt W1 Ξq T (Cq, M') i y k (Cq ∖ ∅, <[i := e1']> M').
  Proof.
    intros Hi Hs' Ny. destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hc).
    destruct (thread_back R e e' _ e1' Hc Hs') as (a & a' & Ha & Ha' & Har & Ho').
    destruct a'; simpl in Ho'; try done. subst.
    destruct a as [| | | | | | | | |b|od8]; simpl in Har; try done.
    destruct (thread_fwd R e e' (ABra b) (LSess (SBra b k)) (LSess (SBra y k)) e1' Hc Ha) as (e1 & Hs1 & Hc1); [done|done|done|].
    destruct (subj_iface i e _ e1 b y He Hs1 eq_refl Har Ny) as (Hb & -> & Nb & ND).
    assert (istep (Cp, M) (EvOffer i (SBra b k)) (Cp ∖ ∅, <[i := e1]> M)) as Hst.
    { eapply p_act_session; [done|done|]. simpl. set_solver. }
    pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & H6 & _).
    destruct (H6 _ _ _ _ Hst) as (S0 & x & fm & S1 & S2 & Ξ' & Lb & U & EΞ' & Hcn & A).
    simpl in EΞ', A. rewrite ?difference_empty_L in EΞ', A.
    destruct (off_transfer (c_take κ) Ξ' (<[b := (bsel k S1 S2, bra_pt x k)]> Σ) Cp (<[i := e1]> M) (<[i := e1']> M'))
      as [Eq' A']; try done.
    { rewrite dom_insert_L. set_solver. }
    { intros o Ho HD. rewrite lookup_insert_ne; [done|]. by intros ->. }
    { by apply mrel_insert; [apply Hr|]. }
    { intros N HN. rewrite HN in Hcn. destruct Hcn as (Ξ0 & (? & ? & ? & ? & ? & ? & Ξ1 & _ & _ & HL1 & ->) & Hg9).
      refine (hshD_hghost h D ∅ Ξ _ Ξ' _ _ Hg9); [intros o9 Ho9; exfalso; revert Ho9; apply not_elem_of_empty|]. apply hshD_insert; [done|]. apply (hshD_hlow _ _ _ _ _ _ HL1). }
    rewrite <-Eq1 in Eq', A'. rewrite ?difference_empty_L.
    exists S0, x, fm, S1, S2, (hforget D (gren h Ξ')). split_and!.
    - simpl. rewrite EΨq0. by apply lookupΨq.
    - done.
    - simpl. rewrite Eq', EΣq0. by apply kren_sdrop_insert.
    - revert Hcn. apply cnt_map. intros N Hnx. exact (hnext_fobra Cp _ D h i b k Ξ Ξ' (pheld Σ p) hinj HPh Hd Hchp HCpq HDc ND Hnx).
    - exact A'.
  Qed.

  Local Lemma off_link i y1 y2 e' e1' : M' !! i = Some e' →
    tstep e' (LSess (SLink ({[y1]} ∪ {[y2]}))) e1' → subjs (SLink ({[y1]} ∪ {[y2]})) ## Cq →
    mq_link κ cm n (Pm κ cm) Xt W1 Ξq T (Cq, M') i ({[y1]} ∪ {[y2]}) (Cq ∖ ∅, <[i := e1']> M').
  Proof.
    intros Hi Hs' Hsj. destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hc).
    destruct (thread_back R e e' _ e1' Hc Hs') as (a & a' & Ha & Ha' & Har & Ho').
    destruct a'; simpl in Ho'; try done. destruct a; simpl in Har; try done. destruct Har as [Rb1 Rb2].
    rename o1 into z1, o2 into z2, o0 into b1, o3 into b2.
    simpl in Hsj. rewrite set_map_union_L, !set_map_singleton_L in Hsj.
    assert (ech z1 ∉ Cq ∧ ech z2 ∉ Cq) as [Nz1 Nz2].
    { destruct (upair_cases y1 y2 z1 z2 Ho') as [[-> ->]|[-> ->]]; set_solver. }
    assert (∀ b z, R b z → ech z ∉ Cq → ech b ∉ Cp) as Hnp.
    { intros b z Rb Nz Hp. apply Nz. rewrite (Rb (or_intror (or_intror Hp))), Eq1, gch_ech.
      apply elem_of_union_l. by apply elem_of_map_2. }
    destruct (thread_fwd R e e' (ALink b1 b2) (LSess (SLink ({[b1]} ∪ {[b2]}))) (LSess (SLink ({[y1]} ∪ {[y2]}))) e1' Hc Ha)
      as (e1 & Hs1 & Hc1); [done|done|done|].
    assert (istep (Cp, M) (EvOffer i (SLink ({[b1]} ∪ {[b2]}))) (Cp ∖ ∅, <[i := e1]> M)) as Hst.
    { eapply p_act_session; [done|done|]. simpl. rewrite set_map_union_L, !set_map_singleton_L.
      pose proof (Hnp b1 z1 Rb1 Nz1). pose proof (Hnp b2 z2 Rb2 Nz2). set_solver. }
    pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H7 & _).
    destruct (H7 _ _ _ Hst) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Ξ' & Eos & No & L1m & L2m & Hsd & EΞ' & Hcn & A).
    simpl in EΞ', A. rewrite ?difference_empty_L in EΞ', A.
    assert (Σ !! o1 = Some (S1, x)) as L1 by (apply lookup_mproj_Some; eauto).
    assert (Σ !! o2 = Some (S2, x‾)) as L2 by (apply lookup_mproj_Some; eauto).
    assert (o1 ∈ dom Σ) as Ho1 by (by eapply elem_of_dom_2). assert (o2 ∈ dom Σ) as Ho2 by (by eapply elem_of_dom_2).
    assert (b1 ∈ dom Σ ∧ b2 ∈ dom Σ) as [Hb1 Hb2].
    { destruct (upair_cases b1 b2 o1 o2 Eos) as [[-> ->]|[-> ->]]; by split. }
    assert (z1 = h b1) as -> by (apply Rb1; by left). assert (z2 = h b2) as -> by (apply Rb2; by left).
    assert (({[y1]} ∪ {[y2]} : gset cend) = {[h o1]} ∪ {[h o2]}) as Eys.
    { rewrite Ho'. destruct (upair_cases b1 b2 o1 o2 Eos) as [[-> ->]|[-> ->]]; [done|apply (comm_L (∪))]. }
    assert (ech (h o1) ∉ D ∧ ech (h o2) ∉ D) as [D1 D2].
    { assert (∀ z, ech z ∉ Cq → ech z ∉ D) as HqD.
      { intros z Nz HzD. apply Nz. rewrite Eq1. by apply elem_of_union_r. }
      destruct (upair_cases b1 b2 o1 o2 Eos) as [[<- <-]|[<- <-]]; split; by apply HqD. }
    destruct (off_transfer (c_link κ) Ξ' (delete o1 (delete o2 Σ)) Cp (<[i := e1]> M) (<[i := e1']> M'))
      as [Eq' A']; try done.
    { rewrite !dom_delete_L. set_solver. }
    { intros o Ho HD. rewrite !lookup_delete_ne; [done| |]; intros ->; [apply D2|apply D1]; done. }
    { by apply mrel_insert; [apply Hr|]. }
    { intros N HN. rewrite HN in Hcn. destruct Hcn as (Ξ0 & (? & ? & _ & _ & _ & ->) & Hg9).
      refine (hshD_hghost h D ∅ Ξ _ Ξ' _ _ Hg9); [intros o9 Ho9; exfalso; revert Ho9; apply not_elem_of_empty|]. apply hshD_delete, hshD_delete, hshD_refl. }
    rewrite <-Eq1 in Eq', A'. rewrite ?difference_empty_L.
    exists (h o1), (h o2), S1, S2, x, fm1, fm2, (hforget D (gren h Ξ')). split_and!.
    - done.
    - intros E. apply No. apply hinj; [by left|by left|done].
    - simpl. rewrite EΨq0. by apply lookupΨq.
    - simpl. rewrite EΨq0. by apply lookupΨq.
    - done.
    - simpl. rewrite Eq', EΣq0. rewrite kren_sdrop_delete_gen; [|apply (kinj_sub h Σ); [rewrite dom_delete_L; set_solver|apply Hk]|rewrite dom_delete_L; set_solver].
      by rewrite kren_sdrop_delete.
    - revert Hcn. apply cnt_map. intros N Hnx. rewrite Eos in Hnx.
      destruct (hnext_gren_olink _ h i o1 o2 Ξ Ξ' HkΞ Hnx) as (p1 & p2 & Ep & Np & Hl0 & Hl' & Eg & Hg9).
      destruct (hlinkok_dom _ _ _ _ Hl0) as [Dp1 Dp2].
      assert (ech (h p1) ∉ D ∧ ech (h p2) ∉ D) as [Dq1 Dq2].
      { destruct (upair_cases o1 o2 p1 p2 Ep) as [[-> ->]|[-> ->]]; done. }
      assert (hforget D (gren h (delete p1 (delete p2 Ξ))) = delete (h p1) (delete (h p2) Ξq)) as Eg'.
      { by rewrite Eg, !hforget_delete. }
      exists (hforget D (gren h (delete p1 (delete p2 Ξ)))). split; last first.
      { apply (hghost_fuse_off Cp Cq D h _ Ξ' (pheld Σ p)); [exact hinj| |apply Hd|exact Hchp|exact HCpq|apply HDc|exact Hg9].
        intros o [Ho|Ho]; apply HPh; [left; rewrite !dom_delete_L in Ho; clear -Ho; set_solver|by right]. }
      assert (hlinkok i (h p1) (h p2) Ξq) as Hlq.
      { destruct Hl' as (T1 & T2 & z & c1 & d1 & c2 & d2 & G1 & G2 & GG).
        exists T1, T2, z, c1, d1, c2, d2. by rewrite !hforget_lookup_ifc. }
      exists (h p1), (h p2). split_and!; [|intros E; apply Np; apply hinj; [|left|done]..|done|done].
      + rewrite Eys. destruct (upair_cases o1 o2 p1 p2 Ep) as [[-> ->]|[-> ->]]; [done|apply (comm_L (∪))].
      + left. destruct (upair_cases o1 o2 p1 p2 Ep) as [[-> ->]|[-> ->]]; done.
      + destruct (upair_cases o1 o2 p1 p2 Ep) as [[-> ->]|[-> ->]]; done.
    - exact A'.
  Qed.
  Local Lemma kren_iff (X : senv) o' v : kinj h X → kren h X !! o' = Some v ↔ ∃ o, o' = h o ∧ X !! o = Some v.
  Proof. intros Hx. split; [apply kren_lookup_inv|]. intros (o & -> & Ho). by apply kren_lookup. Qed.

  Local Lemma crel_emap_eq e e' : crel R e e' → (∀ o, o ∈ fends e → hd o) → e' = emap h e.
  Proof.
    induction 1; simpl; intros Hall; f_equal;
      try (apply IHcrel; intros; apply Hall; set_solver);
      try (apply IHcrel1; intros; apply Hall; set_solver);
      try (apply IHcrel2; intros; apply Hall; set_solver);
      try (apply IHcrel3; intros; apply Hall; set_solver).
    match goal with H : R ?o ?o' |- ?o' = h ?o => apply H, Hall; set_solver end.
  Qed.

  Local Lemma off_send i y w' e' e1' : M' !! i = Some e' →
    tstep e' (LSess (SSend y w')) e1' → ech y ∉ Cq →
    mq_send κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) Xt W1 Ξq T (Cq, M') i y w' (Cq ∖ fchans w', <[i := e1']> M').
  Proof.
    intros Hi Hs' Ny. destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hc).
    destruct (thread_back R e e' _ e1' Hc Hs') as (a & a' & Ha & Ha' & Har & Ho').
    destruct a'; simpl in Ho'; try done. destruct Ho' as [-> ->].
    destruct a as [| | | | |b w| | | | |od8]; simpl in Har; try done. destruct Har as [Rb Rw].
    destruct (thread_fwd R e e' (ASend b w) (LSess (SSend b w)) (LSess (SSend y w')) e1' Hc Ha) as (e1 & Hs1 & Hc1); [done|done|done|].
    destruct (subj_iface i e _ e1 b y He Hs1 eq_refl Rb Ny) as (Hb & -> & Nb & ND).
    assert (istep (Cp, M) (EvOffer i (SSend b w)) (Cp ∖ fchans w, <[i := e1]> M)) as Hst.
    { eapply p_act_session; [done|done|]. simpl. set_solver. }
    pose proof HC as (_ & _ & _ & _ & H2 & _).
    destruct (H2 _ _ _ _ Hst)
      as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ' & LbΨ & U0 & DvrΨ & EdelΨ & HΘe & Hss & EΨout & EΞ' & Hcnt & AV & AP).
    change ((Cp, M).1) with Cp in *.
    pose proof (send_exact_hifc _ _ _ _ _ _ _ EdelΨ EΨout HΘe) as HΘx.
    rewrite (sscope_set _ _ _ _ HΘx) in EΞ', AP. simpl in EΞ'. revert Hcnt.
    set (Σv := mproj Ψv) in *. set (Σr := mproj Ψr) in *.
    assert (Σ !! b = Some (S0, x)) as Lb by (apply lookup_mproj_Some; eauto).
    assert (Σv ##ₘ Σr) as Dvr by (by apply mdisj).
    assert (delete b Σ = Σv ∪ Σr) as Edel by (by rewrite <-mproj_delete, EdelΨ, mproj_union).
    assert (∀ o, o ∈ dom Θe → ech o ∈ Cp) as HΘp by (intros o Ho; by apply HΘe).
    destruct Hss as (Ss1 & Ss2 & Ss3).
    assert (∀ o, o ∈ dom Σe → ech o ∈ Cp) as HΣep.
    { intros o Ho. apply Ss2 in Ho as [Ho _]. rewrite <-ech_edual. by apply HΘp. }
    assert (∀ o v, Σv !! o = Some v → Σ !! o = Some v ∧ o ≠ b) as Lv.
    { intros o v Hv. assert ((Σv ∪ Σr) !! o = Some v) as H' by (by apply lookup_union_Some_l).
      rewrite <-Edel in H'. apply lookup_delete_Some in H' as [? ?]. done. }
    assert (∀ o v, Σr !! o = Some v → Σ !! o = Some v ∧ o ≠ b) as Lr.
    { intros o v Hv. assert ((Σv ∪ Σr) !! o = Some v) as H' by (by apply lookup_union_Some_r).
      rewrite <-Edel in H'. apply lookup_delete_Some in H' as [? ?]. done. }
    assert (∀ o v, Σ !! o = Some v → o ≠ b → Σv !! o = Some v ∨ Σr !! o = Some v) as Lvr.
    { intros o v Hv Nob. assert ((Σv ∪ Σr) !! o = Some v) as H' by (rewrite <-Edel; by apply lookup_delete_Some).
      apply lookup_union_Some in H' as [?|?]; auto. }
    assert (∀ X : senv, (∀ o, o ∈ dom X → pheld Σ p o) → kinj h X) as Hkh.
    { intros X HXh o1 o2 v1 v2 K1 K2 E. apply hinj; [apply HXh; by eapply elem_of_dom_2|apply HXh; by eapply elem_of_dom_2|done]. }
    assert (∀ o, o ∈ dom Σv → o ∈ dom Σ) as DvΣ by (intros o [v Hv]%elem_of_dom; eapply elem_of_dom_2, Lv; eauto).
    assert (∀ o, o ∈ dom Σr → o ∈ dom Σ) as DrΣ by (intros o [v Hv]%elem_of_dom; eapply elem_of_dom_2, Lr; eauto).
    assert (∀ o, o ∈ dom Σ → ech o ∉ Cp) as HΣC.
    { intros o Ho Hp. apply (HC1 (ech o) Hp). by apply elem_of_chans_of. }
    (* the value and its ends *)
    assert (∃ j, Vm κ cm j W1 Ψout (payload_at m U x) w) as [jv HVj].
    { destruct AV as [A0 A1]. destruct (decide (c_give κ = 0)) as [Hz0|Hz0]; [exists n; by apply A0|].
      exists ozero. apply A1; [done|done|by right]. }
    assert (dom Σv ∪ dom Θe = dom Ψout) as Hfw by (by rewrite <-dom_mproj, EΨout, dom_union_L).
    (* the images *)
    assert (kinj h (Σv ∪ Σr ∪ Θe ∪ Σe)) as Hkall.
    { apply Hkh. intros o Ho. rewrite !dom_union_L, !elem_of_union in Ho.
      destruct Ho as [[[Ho|Ho]|Ho]|Ho]; [left; by apply DvΣ|left; by apply DrΣ|right; by apply HΘp|right; by apply HΣep]. }
    assert (∀ X : senv, (∀ o, o ∈ dom X → o ∈ dom (Σv ∪ Σr ∪ Θe ∪ Σe)) → kinj h X) as Hksub.
    { intros X HXs. by apply (kinj_sub h (Σv ∪ Σr ∪ Θe ∪ Σe)). }
    set (KV := kren h Σv). set (KR := kren h Σr). set (KE := kren h Σe). set (KΘ := kren h Θe).
    assert (kinj h Σv ∧ kinj h Σr ∧ kinj h Θe ∧ kinj h Σe) as (Kv & Kr & Kt & Ke).
    { split_and!; apply Hksub; intros o Ho; rewrite !dom_union_L, !elem_of_union; tauto. }
    set (VD := filter (λ oe : cend * (sty * point), ech oe.1 ∈ D) KV).
    set (DS := set_map ech (dom VD) : gset chan).
    set (RP := filter (λ oe : cend * (sty * point), ech oe.1 ∈ DS) KR).
    set (D' := D ∖ DS).
    (* lookups *)
    assert (∀ o' v, KV !! o' = Some v ↔ ∃ o, o' = h o ∧ Σv !! o = Some v) as LKV by (intros; by apply kren_iff).
    assert (∀ o' v, KR !! o' = Some v ↔ ∃ o, o' = h o ∧ Σr !! o = Some v) as LKR by (intros; by apply kren_iff).
    assert (∀ o' v, KE !! o' = Some v ↔ ∃ o, o' = h o ∧ Σe !! o = Some v) as LKE by (intros; by apply kren_iff).
    assert (∀ o' v, KΘ !! o' = Some v ↔ ∃ o, o' = h o ∧ Θe !! o = Some v) as LKΘ by (intros; by apply kren_iff).
    (* an image of an end of Σ lies on a channel of D or on no channel of q *)
    assert (∀ o, o ∈ dom Σ → ech (h o) ∉ (set_map (gch h) Cp : gset chan)) as HΣq.
    { intros o Ho Hin. apply elem_of_map in Hin as (c & Ec & Zc). apply (HΣC o Ho).
      by rewrite (hd_chan o c (or_introl Ho) Zc Ec). }
    assert (∀ o, ech o ∈ Cp → ech (h o) ∈ (set_map (gch h) Cp : gset chan)) as HCq.
    { intros o Ho. rewrite gch_ech. by apply elem_of_map_2. }
    assert (∀ o, o ∈ dom Σv → o ∈ dom Σ ∧ o ≠ b) as Fv.
    { intros o [v Hv]%elem_of_dom. destruct (Lv o v Hv) as [A B]. split; [by eapply elem_of_dom_2|done]. }
    assert (∀ o, o ∈ dom Σr → o ∈ dom Σ ∧ o ≠ b) as Fr.
    { intros o [v Hv]%elem_of_dom. destruct (Lr o v Hv) as [A B]. split; [by eapply elem_of_dom_2|done]. }
    assert (∀ u1 u2, pheld Σ p u1 → pheld Σ p u2 → h u1 = h u2 → u1 = u2) as Zi by (intros; by apply hinj).
    assert (∀ o' v, VD !! o' = Some v ↔ (∃ o, o' = h o ∧ Σv !! o = Some v) ∧ ech o' ∈ D) as LVD.
    { intros o' v. unfold VD. rewrite map_lookup_filter_Some, LKV. done. }
    assert (∀ o' v, RP !! o' = Some v ↔ (∃ o, o' = h o ∧ Σr !! o = Some v) ∧ ech o' ∈ DS) as LRP.
    { intros o' v. unfold RP. rewrite map_lookup_filter_Some, LKR. done. }
    assert (∀ c, c ∈ DS ↔ ∃ o v, Σv !! o = Some v ∧ ech (h o) = c ∧ c ∈ D) as LDS.
    { intros c. unfold DS. rewrite elem_of_map. split.
      - intros (o' & -> & [v Hv]%elem_of_dom). apply LVD in Hv as ((o & -> & Ho) & HD). eauto.
      - intros (o & v & Ho & <- & HD). exists (h o). split; [done|]. apply elem_of_dom. exists v. apply LVD. eauto. }
    assert (DS ⊆ D) as HDS by (intros c (? & ? & _ & _ & ?)%LDS; done).
    (* O2, O3 *)
    assert (sdrop D KV ##ₘ sdrop D KR) as O2.
    { apply map_disjoint_spec. intros o' v1 v2 A1 A2. apply sdrop_lookup in A1 as [A1 _], A2 as [A2 _].
      apply LKV in A1 as (u1 & -> & U1). apply LKR in A2 as (u2 & E2 & U2).
      assert (u1 = u2) as <- by (apply Zi; [left; apply (Fv u1); by eapply elem_of_dom_2|left; apply (Fr u2); by eapply elem_of_dom_2|done]).
      exact (proj1 (map_disjoint_spec Σv Σr) Dvr u1 _ _ U1 U2). }
    assert (delete (h b) Σq = sdrop D KV ∪ sdrop D KR) as O3.
    { apply map_eq. intros o'. apply option_eq. intros v. rewrite lookup_delete_Some, (lookup_union_Some _ _ _ _ O2), !sdrop_lookup, LKV, LKR.
      split.
      - intros [Nb' [L ND']]. destruct (kren_lookup_inv _ _ _ _ L) as (u & -> & Lu).
        assert (u ≠ b) as Nub by (intros ->; done).
        destruct (Lvr u v Lu Nub) as [?|?]; [left|right]; eauto.
      - intros [[(u & -> & Lu) ND']|[(u & -> & Lu) ND']].
        + destruct (Lv u v Lu) as [Lu' Nub]. split; [|split; [by apply kren_lookup; [apply Hk|]|done]].
          intros E. apply Nub. apply Zi; [left; by eapply elem_of_dom_2|by left|done].
        + destruct (Lr u v Lu) as [Lu' Nub]. split; [|split; [by apply kren_lookup; [apply Hk|]|done]].
          intros E. apply Nub. apply Zi; [left; by eapply elem_of_dom_2|by left|done]. }
    (* the channels of the parts *)
    assert (∀ o', o' ∈ dom KΘ → ech o' ∈ (set_map (gch h) Cp : gset chan)) as CΘ.
    { intros o' [v Hv]%elem_of_dom. apply LKΘ in Hv as (u & -> & Hu). apply HCq, HΘp. by eapply elem_of_dom_2. }
    assert (∀ o', o' ∈ dom KE → ech o' ∈ (set_map (gch h) Cp : gset chan)) as CE.
    { intros o' [v Hv]%elem_of_dom. apply LKE in Hv as (u & -> & Hu). apply HCq, HΣep. by eapply elem_of_dom_2. }
    assert (∀ o', o' ∈ dom VD → ech o' ∈ D) as CV by (intros o' [v Hv]%elem_of_dom; by apply LVD in Hv as [_ ?]).
    assert (∀ o', o' ∈ dom RP → ech o' ∈ D) as CR by (intros o' [v Hv]%elem_of_dom; apply LRP in Hv as [_ ?]; by apply HDS).
    assert (∀ c, c ∈ D → c ∈ (set_map (gch h) Cp : gset chan) → False) as CDC by (intros c ? ?; by apply (HDc c)).
    assert (KΘ ##ₘ VD) as DΘV.
    { apply map_disjoint_dom. intros o' A B. by apply (CDC (ech o')); [apply CV|apply CΘ]. }
    assert (KE ##ₘ RP) as DER.
    { apply map_disjoint_dom. intros o' A B. by apply (CDC (ech o')); [apply CR|apply CE]. }
    assert (∀ t, t ∈ dom Σv → t ∉ dom Σr) as Nvr.
    { intros t A B. apply elem_of_dom in A as [? A], B as [? B].
      exact (proj1 (map_disjoint_spec Σv Σr) Dvr t _ _ A B). }
    assert (∀ u, u ∈ dom Σ → ech (h u) ∈ D → ∃ v T1 z T2, h v = edual (h u) ∧ Σ !! u = Some (T1, z) ∧
        Σ !! v = Some (T2, z‾) ∧ sdual T1 T2 ∧ v ≠ b) as Hpart.
    { intros u Hu HD. destruct (Hdp (h u) HD) as (T1 & z & T2 & K3 & K4 & Hs3).
      destruct (kren_lookup_inv _ _ _ _ K4) as (v & Ev & Lv'). exists v, T1, z, T2. split_and!; [done| |done|done|].
      - by apply (kren_lookup_held h Σ u) in K3; [|apply Hk|done].
      - intros ->. apply ND. by rewrite <-Ev, ech_edual. }
    (* O4 *)
    assert (∀ o', o' ∈ dom (KΘ ∪ VD) ↔ o' ∈ (set_map h (dom Ψout) : gset cend) ∧ ech o' ∈ Cq) as O4.
    { intros o'. rewrite dom_union_L, elem_of_union, <-Hfw, elem_of_map, Eq1. split.
      - intros [A|A].
        + split; [|apply elem_of_union_l; by apply CΘ]. apply elem_of_dom in A as [v A]. apply LKΘ in A as (u & -> & A).
          exists u. split; [done|]. apply elem_of_union_r. by eapply elem_of_dom_2.
        + split; [|apply elem_of_union_r; by apply CV]. apply elem_of_dom in A as [v A]. apply LVD in A as ((u & -> & A) & _).
          exists u. split; [done|]. apply elem_of_union_l. by eapply elem_of_dom_2.
      - intros [(u & -> & Hu) Hq]. apply elem_of_union in Hu as [Hu|Hu].
        + right. apply elem_of_dom in Hu as [v Hv]. apply elem_of_dom. exists v. apply LVD. split; [eauto|].
          apply elem_of_union in Hq as [Hq|Hq]; [|done]. exfalso. apply (HΣq u); [by apply Fv; eapply elem_of_dom_2|done].
        + left. apply elem_of_dom in Hu as [v Hv]. apply elem_of_dom. exists v. apply LKΘ. eauto. }
    (* O5 *)
    assert (∀ o', o' ∈ dom Σq → ech o' ∉ D ∧ ech o' ∉ (set_map (gch h) Cp : gset chan)) as CΣq.
    { intros o' [v Hv]%elem_of_dom. destruct (lookupq_inv o' v Hv) as (u & -> & Lu & ND'). split; [done|].
      apply HΣq. by eapply elem_of_dom_2. }
    assert (ifc_send Σq (KE ∪ RP) (KΘ ∪ VD)) as O5.
    { split_and!.
      - intros o' Ho'. rewrite dom_union_L, elem_of_union in Ho'.
        split; intros A; apply CΣq in A as [A1 A2]; rewrite ?ech_edual in A1, A2;
          destruct Ho' as [Ho'|Ho']; [apply A2, CΘ|apply A1, CV|apply A2, CΘ|apply A1, CV]; done.
      - intros o'. rewrite !dom_union_L, !elem_of_union. split.
        + intros [A|A].
          * apply elem_of_dom in A as [v A]. apply LKE in A as (u & -> & A).
            assert (u ∈ dom Σe) as A' by (by eapply elem_of_dom_2). apply Ss2 in A' as [B1 B2].
            split.
            -- left. apply elem_of_dom in B1 as [v' B1]. apply elem_of_dom. exists v'. apply LKΘ. exists (edual u). by rewrite Hd.
            -- intros [C1|C1].
               ++ apply elem_of_dom in C1 as [v' C1]. apply LKΘ in C1 as (u' & E' & C1).
                  apply B2. assert (u = u') as -> by (apply Zi; [right; apply HΣep; by eapply elem_of_dom_2|right; apply HΘp; by eapply elem_of_dom_2|done]).
                  by eapply elem_of_dom_2.
               ++ apply (CDC (ech (h u))); [by apply CV|apply HCq, HΣep; by eapply elem_of_dom_2].
          * apply elem_of_dom in A as [v A]. apply LRP in A as ((u & -> & A) & HDSu).
            apply LDS in HDSu as (t & vt & Ht & Et & HDt). symmetry in Et. apply ech_eq in Et as [Et|Et].
            -- exfalso. apply (Nvr t); [by eapply elem_of_dom_2|].
               assert (u = t) as <- by (apply Zi; [left; apply Fr; by eapply elem_of_dom_2|left; apply Fv; by eapply elem_of_dom_2|done]).
               by eapply elem_of_dom_2.
            -- split.
               ++ right. apply elem_of_dom. exists vt. apply LVD. split; [exists t; split; [by rewrite Et|done]|].
                  by rewrite ech_edual.
               ++ intros [C1|C1].
                  ** apply (CDC (ech (h u))); [done|by apply CΘ].
                  ** apply elem_of_dom in C1 as [v' C1]. apply LVD in C1 as ((t' & E' & C1) & _).
                     assert (u = t') as <- by (apply Zi; [left; apply Fr; by eapply elem_of_dom_2|left; apply Fv; by eapply elem_of_dom_2|done]).
                     apply (Nvr u); by eapply elem_of_dom_2.
        + intros [[A|A] N]; apply Decidable.not_or in N as [N1 N2].
          * apply elem_of_dom in A as [v A]. apply LKΘ in A as (t & Et & A).
            assert (edual t ∈ dom Σe) as B.
            { apply Ss2. rewrite edual_edual. split; [by eapply elem_of_dom_2|]. intros C.
              apply N1. apply elem_of_dom in C as [v' C]. apply elem_of_dom. exists v'. apply LKΘ. exists (edual t).
              by rewrite Hd, <-Et, edual_edual. }
            left. apply elem_of_dom in B as [v' B]. apply elem_of_dom. exists v'. apply LKE. exists (edual t).
            by rewrite Hd, <-Et, edual_edual.
          * apply elem_of_dom in A as [v A]. apply LVD in A as ((t & Et & A) & HDt).
            rewrite Et in HDt. destruct (Hpart t (proj1 (Fv t (elem_of_dom_2 _ _ _ A))) HDt) as (u & T1 & z & T2 & Eu & _ & Lu & _ & Nub).
            assert (o' = h u) as Eo' by (by rewrite Eu, <-Et, edual_edual).
            destruct (Lvr u _ Lu Nub) as [Lu'|Lu'].
            -- exfalso. apply N2. apply elem_of_dom. exists (T2, z‾). apply LVD. split; [eauto|]. by rewrite Eo', Eu, ech_edual.
            -- right. apply elem_of_dom. exists (T2, z‾). apply LRP. split; [eauto|]. apply LDS.
               exists t, v. split_and!; [done|by rewrite Eo', Eu, ech_edual|by rewrite Eo', Eu, ech_edual].
      - intros o' S1 z1 A. rewrite (lookup_union_Some _ _ _ _ DΘV) in A. destruct A as [A|A].
        + apply LKΘ in A as (t & -> & A). destruct (Ss3 t S1 z1 A) as (S1' & B & Hsd1). exists S1'. split; [|done].
          rewrite <-Hd. apply lookup_union_Some_raw in B as [B|[B0 B]].
          * apply lookup_union_Some_l. apply lookup_union_Some_l. apply LKE. eauto.
          * apply lookup_union_Some_raw. right. split; [|apply lookup_union_Some_l; apply LKΘ; eauto].
            apply lookup_union_None. split.
            -- apply eq_None_not_Some. intros [v' C]. apply LKE in C as (u & E' & C).
               assert (edual t = u) as <- by (apply Zi; [right; rewrite ech_edual; apply HΘp; by eapply elem_of_dom_2
                 |right; apply HΣep; by eapply elem_of_dom_2|done]). congruence.
            -- apply eq_None_not_Some. intros [v' C]. apply (CDC (ech (h (edual t)))).
               ++ apply CR. by eapply elem_of_dom_2.
               ++ apply HCq. rewrite ech_edual. apply HΘp. by eapply elem_of_dom_2.
        + apply LVD in A as ((t & -> & A) & HDt).
          destruct (Hpart t (proj1 (Fv t (elem_of_dom_2 _ _ _ A))) HDt) as (u & T1 & z & T2 & Eu & Lt & Lu & Hsd & Nub).
          destruct (Lv t _ A) as [At _]. rewrite At in Lt. injection Lt as <- <-.
          exists T2. split; [|done]. rewrite <-Eu.
          assert (KE !! h u = None) as NE.
          { apply eq_None_not_Some. intros [v' C]. apply (CDC (ech (h u))); [rewrite Eu, ech_edual; done|apply CE; by eapply elem_of_dom_2]. }
          destruct (Lvr u _ Lu Nub) as [Lu'|Lu'].
          * apply lookup_union_Some_raw. right. split.
            -- apply lookup_union_None. split; [done|]. apply eq_None_not_Some. intros [v' C]. apply LRP in C as ((r & Er & C) & _).
               assert (u = r) as <- by (apply Zi; [left; apply Fv; by eapply elem_of_dom_2|left; apply Fr; by eapply elem_of_dom_2|done]).
               apply (Nvr u); by eapply elem_of_dom_2.
            -- apply lookup_union_Some_raw. right. split.
               ++ apply eq_None_not_Some. intros [v' C]. apply (CDC (ech (h u))); [rewrite Eu, ech_edual; done|apply CΘ; by eapply elem_of_dom_2].
               ++ apply LVD. split; [eauto|]. by rewrite Eu, ech_edual.
          * apply lookup_union_Some_l. apply lookup_union_Some_raw. right. split; [done|].
            apply LRP. split; [eauto|]. apply LDS. exists t, (S1, z1). split_and!; [done|by rewrite Eu, ech_edual|by rewrite Eu, ech_edual]. }
    (* O6: the payload *)
    assert (kren h (Σv ∪ Θe) = sdrop D KV ∪ (KΘ ∪ VD)) as O6.
    { assert (kinj h (Σv ∪ Θe)) as K by (apply Hksub; intros o Ho; rewrite !dom_union_L in Ho |- *; clear -Ho; set_solver).
      rewrite kren_union by done. fold KV KΘ.
      rewrite <-(map_filter_union_complement (λ oe : cend * (sty * point), ech oe.1 ∈ D) KV) at 1. fold VD.
      change (filter (λ oe : cend * (sty * point), ¬ ech oe.1 ∈ D) KV) with (sdrop D KV).
      assert (VD ##ₘ sdrop D KV) as DV by apply map_disjoint_filter_complement.
      assert (KV ##ₘ KΘ) as DVT.
      { apply map_disjoint_spec. intros o' v1 v2 A B. apply LKV in A as (u & -> & A). apply LKΘ in B as (u' & E' & B).
        assert (u = u') as <- by (apply Zi; [left; apply Fv; by eapply elem_of_dom_2|right; apply HΘp; by eapply elem_of_dom_2|done]).
        apply (HΣC u); [apply Fv; by eapply elem_of_dom_2|apply HΘp; by eapply elem_of_dom_2]. }
      rewrite (map_union_comm VD) by done. rewrite <-(assoc_L (∪)). f_equal. apply map_union_comm.
      by apply map_disjoint_sym. }
    (* O7: the successor *)
    set (Σ1 := <[b := (S, x⁺)]> (Σr ∪ Σe)).
    assert (Σr ##ₘ Σe) as Dre.
    { apply map_disjoint_dom. intros o A B. apply (HΣC o); [by apply Fr|by apply HΣep]. }
    assert (∀ o, o ∈ dom Σ1 ↔ o = b ∨ o ∈ dom Σr ∨ o ∈ dom Σe) as DΣ1.
    { intros o. unfold Σ1. rewrite dom_insert_L, dom_union_L, !elem_of_union, elem_of_singleton. done. }
    assert (∀ o, o ∈ dom Σ1 → pheld Σ p o) as HΣ1.
    { intros o Ho. apply DΣ1 in Ho as [->|[Ho|Ho]]; [by left|left; by apply Fr|right; by apply HΣep]. }
    assert (kinj h Σ1) as K1 by (by apply Hkh).
    assert (∀ o, o ∈ dom Σv → o ∉ dom Σ1 ∧ ech o ∉ Cp) as Vout.
    { intros o Ho. split.
      - intros Hin. apply DΣ1 in Hin as [->|[Hin|Hin]].
        + by apply (Fv b Ho).
        + by apply (Nvr o).
        + by apply (HΣC o); [apply Fv|apply HΣep].
      - apply HΣC. by apply Fv. }
    set (C1 := Cp ∖ mchans (dom Ψout)).
    assert (sdrop D' (kren h Σ1) = <[h b := (S, x⁺)]> (sdrop D KR ∪ (KE ∪ RP))) as EΣ1.
    { assert (sdrop D KR ##ₘ KE ∪ RP) as DRE.
      { apply map_disjoint_union_r. split.
        - apply map_disjoint_spec. intros o' v1 v2 A B. apply sdrop_lookup in A as [A _].
          apply LKR in A as (u & -> & A). apply LKE in B as (u' & E' & B).
          assert (u = u') as <- by (apply Zi; [left; apply Fr; by eapply elem_of_dom_2|right; apply HΣep; by eapply elem_of_dom_2|done]).
          apply (HΣC u); [apply Fr; by eapply elem_of_dom_2|apply HΣep; by eapply elem_of_dom_2].
        - apply map_disjoint_spec. intros o' v1 v2 A B. apply sdrop_lookup in A as [_ A]. apply A, CR. by eapply elem_of_dom_2. }
      apply map_eq. intros o'. apply option_eq. intros v. rewrite sdrop_lookup, kren_iff by done.
      rewrite lookup_insert_Some, (lookup_union_Some _ _ _ _ DRE), (lookup_union_Some _ _ _ _ DER), sdrop_lookup, LKR, LKE, LRP.
      split.
      - intros [(u & -> & Lu) Nu]. unfold Σ1 in Lu. apply lookup_insert_Some in Lu as [[<- <-]|[Nub Lu]]; [by left|right].
        split; [intros E; apply Nub; apply Zi; [by left|apply HΣ1; unfold Σ1; rewrite dom_insert_L; apply elem_of_union_r; by eapply elem_of_dom_2|done]|].
        rewrite (lookup_union_Some _ _ _ _ Dre) in Lu. destruct Lu as [Lu|Lu].
        + destruct (decide (ech (h u) ∈ D)) as [HD|HD]; [right; right; split; [eauto|]|left; split; [eauto|done]].
          unfold D' in Nu. destruct (decide (ech (h u) ∈ DS)); [done|]. exfalso. apply Nu. by apply elem_of_difference.
        + right. left. eauto.
      - intros [[<- <-]|[Nb' [[(u & -> & Lu) ND']|[(u & -> & Lu)|((u & -> & Lu) & HDS')]]]].
        + split; [exists b; split; [done|apply lookup_insert_eq]|]. unfold D'. intros [? _]%elem_of_difference. done.
        + split; [exists u; split; [done|]|unfold D'; intros [? _]%elem_of_difference; done].
          unfold Σ1. rewrite lookup_insert_ne by (intros ->; done). by apply lookup_union_Some_l.
        + split; [exists u; split; [done|]|].
          * unfold Σ1. rewrite lookup_insert_ne by (intros ->; done). apply lookup_union_Some_r; [done|done].
          * unfold D'. intros [HD _]%elem_of_difference. apply (CDC (ech (h u))); [done|apply HCq, HΣep; by eapply elem_of_dom_2].
        + split; [exists u; split; [done|]|].
          * unfold Σ1. rewrite lookup_insert_ne by (intros ->; done). by apply lookup_union_Some_l.
          * unfold D'. intros [_ ?]%elem_of_difference. done. }
    assert (∀ c, c ∈ mchans (dom Ψout) ↔ ∃ u, (u ∈ dom Σv ∨ u ∈ dom Θe) ∧ ech u = c) as Lfw.
    { intros c. unfold mchans. rewrite <-Hfw, elem_of_map. setoid_rewrite elem_of_union. naive_solver. }
    assert (∀ c, c ∈ mchans (set_map h (dom Ψout) : gset cend) ↔ ∃ u, (u ∈ dom Σv ∨ u ∈ dom Θe) ∧ ech (h u) = c) as Lfw'.
    { intros c. unfold mchans. rewrite <-Hfw, elem_of_map. setoid_rewrite elem_of_map.
      setoid_rewrite elem_of_union. naive_solver. }
    assert (set_map (gch h) C1 ∪ D' = Cq ∖ mchans (set_map h (dom Ψout) : gset cend)) as EC1.
    { rewrite Eq1. apply set_eq. intros c. rewrite elem_of_difference, Lfw', !elem_of_union. unfold C1, D'.
      rewrite elem_of_difference. split.
      - intros [(x1 & -> & Hx)%elem_of_map|Zc].
        + apply elem_of_difference in Hx as [Hx Nx]. split; [left; by apply elem_of_map_2|].
          intros (u & [Hu|Hu] & Eu).
          * apply (HΣq u); [by apply Fv|]. rewrite Eu. by apply elem_of_map_2.
          * apply Nx. apply Lfw. exists u. split; [by right|]. by apply (hd_chan u x1); [right; right; apply HΘp|done|].
        + destruct Zc as [ZcD ZcS]. split; [by right|]. intros (u & [Hu|Hu] & Eu).
          * apply ZcS. apply LDS. apply elem_of_dom in Hu as [v Hv]. exists u, v. split_and!; [done|done|done].
          * apply (CDC c); [done|]. rewrite <-Eu. apply HCq, HΘp, Hu.
      - intros [[(x1 & -> & Hx)%elem_of_map|Zc] N].
        + left. apply elem_of_map. exists x1. split; [done|]. apply elem_of_difference. split; [done|].
          intros (u & [Hu|Hu] & <-)%Lfw.
          * by apply (HΣC u); [apply Fv|].
          * apply N. exists u. split; [by right|]. by rewrite gch_ech.
        + right. split; [done|]. intros (u & v & Hu & Eu & _)%LDS. apply N. exists u. split; [left; by eapply elem_of_dom_2|done]. }
    assert (qfuse h D' Σ1 (C1, <[i := e1]> M) (Cq ∖ mchans (set_map h (dom Ψout) : gset cend), <[i := e1']> M')) as Gf.
    { assert (∀ o, pheld Σ1 (C1, soup (<[i := e1]> M)) o → pheld Σ p o) as Hph.
      { intros o [Ho|Ho]; [by apply HΣ1|right]. simpl in Ho. unfold C1 in Ho. set_solver. }
      split_and!.
      - split_and!.
        + apply Hd.
        + intros o1 o2 A B. apply Zi; by apply Hph.
        + intros o1 o2 A B E. destruct (hpart o1 o2 (Hph _ A) (Hph _ B) E) as [?|HD]; [by left|right].
          unfold D'. apply elem_of_difference. split; [done|]. intros (t & vt & Ht & Et & _)%LDS.
          assert (o1 = t ∨ o2 = t) as Ot.
          { symmetry in Et. apply ech_eq in Et as [Et|Et].
            - left. apply Zi; [by apply Hph|left; apply Fv; by eapply elem_of_dom_2|done].
            - right. apply Zi; [by apply Hph|left; apply Fv; by eapply elem_of_dom_2|by rewrite E, Et]. }
          assert (t ∈ dom Σv) as Ht' by (by eapply elem_of_dom_2). destruct (Vout t Ht') as [V1 V2].
          destruct Ot as [<-|<-]; [destruct A as [A|A]|destruct B as [B|B]]; try done; simpl in *; unfold C1 in *; set_solver.
        + intros c A B. apply elem_of_map in B as (x1 & -> & Hx). apply (HDc (gch h x1)); [unfold D' in A; set_solver|].
          apply elem_of_map_2. unfold C1 in Hx. set_solver.
        + intros o' Ho'. assert (ech o' ∈ D ∧ ech o' ∉ DS) as [HD HN] by (unfold D' in Ho'; set_solver).
          destruct (Hdp o' HD) as (T1 & z & T2 & K3 & K4 & Hs3). exists T1, z, T2.
          assert (∀ o'' v, kren h Σ !! o'' = Some v → ech o'' = ech o' → kren h Σ1 !! o'' = Some v) as Hmv.
          { intros o'' v A Eo. destruct (kren_lookup_inv _ _ _ _ A) as (u & -> & Au).
            apply kren_lookup; [done|]. assert (u ≠ b) as Nub by (intros ->; apply ND; by rewrite Eo).
            destruct (Lvr u v Au Nub) as [Av|Ar].
            - exfalso. apply HN. apply LDS. exists u, v. split_and!; [done|done|done].
            - unfold Σ1. rewrite lookup_insert_ne by done. by apply lookup_union_Some_l. }
          split_and!; [by apply Hmv|apply Hmv; [done|by rewrite ech_edual]|done].
      - simpl. by rewrite EC1.
      - apply (mrel_mono_in R); [|by apply mrel_insert; [apply Hr|]]. intros e0 o o' _ _ Hoo' Ho. apply Hoo'.
        destruct Ho as [Ho|[Ho|Ho]].
        + destruct (Hph o (or_introl Ho)) as [?|?]; [by left|by right; right].
        + destruct (Hph (edual o) (or_introl Ho)) as [?|?]; [by right; left|right; right; by rewrite <-ech_edual].
        + right; right. simpl in Ho. unfold C1 in Ho. set_solver. }
    assert (fside D' Σ1 T (C1, soup (<[i := e1]> M))) as Fs1.
    { split.
      - simpl. intros c Zc Zc'. apply chans_of_elem in Zc' as (o & Ho & <-). unfold C1 in Zc.
        apply elem_of_difference in Zc as [Zc Nc]. apply DΣ1 in Ho as [->|[Ho|Ho]].
        + by apply (HΣC b).
        + by apply (HΣC o); [apply Fr|].
        + apply Nc. apply Lfw. exists (edual o). split; [right; by apply Ss2|by rewrite ech_edual].
      - destruct (proj2 Hs) as [HT Hpf].
        split; [done|]. intros o Ho Ho'. apply DΣ1 in Ho, Ho'.
        destruct Ho as [->|[Ho|Ho]], Ho' as [Ho'|[Ho'|Ho']].
        + by apply (edual_ne b).
        + by apply (Hpf b); [|apply Fr].
        + by apply (HΣC b); [|rewrite <-ech_edual; apply HΣep].
        + by apply (Hpf o); [apply Fr|subst].
        + by apply (Hpf o); [apply Fr|apply Fr].
        + by apply (HΣC o); [apply Fr|rewrite <-ech_edual; apply HΣep].
        + apply (HΣC b Hb). rewrite <-Ho', ech_edual. by apply HΣep.
        + by apply (HΣC (edual o)); [apply Fr|rewrite ech_edual; apply HΣep].
        + apply Ss2 in Ho as [_ Ho]. apply Ss2 in Ho' as [Ho' _]. by rewrite edual_edual in Ho'. }
    assert (kinj h (Σv ∪ Θe)) as KvΘ by (apply Hksub; intros o Ho; rewrite !dom_union_L in Ho |- *; clear -Ho; set_solver).
    pose proof EΨq as HEq.
    assert (dom Ψout = dom Σv ∪ dom Θe) as DΨout by (by rewrite <-dom_mproj, EΨout, dom_union_L).
    assert (kinj h Ψout) as KΨout by (apply (kinj_dom h (Σv ∪ Θe)); [by rewrite DΨout, dom_union_L|done]).
    assert (mproj (delete (h b) Ψq) = sdrop D KV ∪ sdrop D KR) as EdelΨq by (by rewrite mproj_delete, HEq).
    destruct (msplit (delete (h b) Ψq) _ _ O2 EdelΨq) as (Ψvq & Ψrq & EΨvr & Dvrq & Evq & Erq).
    intros Hcnt. apply hide_in in Hcnt.
    exists S0, x, fm, m, U, S, Ψvq, Ψrq, (KΘ ∪ VD), (KE ∪ RP), (mren h Ψout), (hforget D' (gren h Ξ')). split_and!.
    - simpl. rewrite EΨq0. by apply lookupΨq.
    - done.
    - exact Dvrq.
    - simpl. rewrite EΨq0. exact EΨvr.
    - intros o' Ho'. by apply O4 in Ho' as [_ ?].
    - simpl. rewrite EΣq0. exact O5.
    - rewrite mproj_mren, EΨout; [|done]. by rewrite O6, Evq.
    - rewrite (sscope_set _ _ _ _ O4). simpl. rewrite hifc_hforget by (rewrite <-EC1; apply union_subseteq_r).
      rewrite (mproj_hifc_fused h D' (Cp ∖ mchans (dom Ψout), <[i := e1]> M) Ξ' (Cq ∖ mchans (set_map h (dom Ψout) : gset cend)));
        [|simpl; rewrite EΞ'; by destruct Gf|simpl; by destruct Gf as (_ & ? & _)].
      simpl. rewrite EΞ'. fold Σ1. by rewrite EΣ1, Erq.
    - apply cnt_of. intros N HN. unfold hidden in Hcnt. rewrite HN in Hcnt. cbn [cnt] in Hcnt.
      destruct Hcnt as (Ho & Hnx & Hdu & Hts & Hun & Hupr).
      assert (∀ e, e ∈ dom Ψout → pheld Σ p e) as HPw.
      { intros e0 He0. rewrite <-Hfw in He0. apply elem_of_union in He0 as [He0|He0]; [left; by apply DvΣ|right; by apply HΘp]. }
      assert (∀ o, o ∈ dom Ξ ∨ ech o ∈ Cp → pheld Σ p o) as HPd.
      { intros o [Ho'|Ho']; [by apply (held_pheld (Cp, M) Ξ)|by right]. }
      assert (∀ o he, Ξ !! o = Some he → fle he.2.2.1 he.2.2.2.1 ∧ is_Some he.2.2.2.1) as Hcap0.
      { intros o he E. destruct (hk_cap (HokN N HN) o he.2) as (_ & ? & ?); [by rewrite lookup_hview, E|done]. }
      pose proof Hnx as (S0' & x' & a' & m' & ξ' & U' & S' & Ξ1 & Ξ2 & E1' & U1' & Hw & HL1 & Hr2 & EΞ'2).
      assert (hghost ∅ Ξ' Ξ') as Hg9 by apply hghost_refl.
      assert (∀ z, z ∈ dom Ξ' → pheld Σ p z) as HΞ'P.
      { intros z Hzz. destruct (hghost_dom _ _ _ z Hg9 Hzz) as [Hzz'|Hzz']; [clear Hzz; rename Hzz' into Hzz|].
        2:{ exfalso. revert Hzz'. apply not_elem_of_empty. }
        rewrite EΞ'2, dom_insert_L in Hzz. apply elem_of_union in Hzz as [->%elem_of_singleton|Hzz]; [by left|].
        apply dom_filter_subseteq in Hzz. apply elem_of_dom in Hzz as [he' E'].
        destruct (Ξ1 !! z) as [he1|] eqn:F1.
        - apply HPd. left. rewrite <-(hlow_dom _ _ _ _ HL1). by eapply elem_of_dom_2.
        - apply HPd. right. by destruct (proj2 Hr2 z he' E' F1) as (? & _). }
      assert (∀ z he, Ξ' !! z = Some he → ech z ∉ Cp → ∃ he0, Ξ !! z = Some he0 ∧ he0.2.2.2 = he.2.2.2) as Tk1.
      { intros z he E Nz. apply (hghost_lookup_out _ _ _ _ _ Hg9) in E; [|apply not_elem_of_empty].
        rewrite EΞ'2 in E. apply lookup_insert_Some in E as [[<- <-]|[_ E]].
        - rewrite E1'. eexists. split; [reflexivity|]. done.
        - apply map_lookup_filter_Some in E as [E _]. rewrite (hopen_out Cp (dom Ψout) Ξ1 Ξ2 z Hr2 Nz) in E.
          destruct (hshD_hlow id {[ech z]} _ _ _ _ HL1 z he E) as (he0 & ? & _ & ?); [by apply elem_of_singleton|].
          by exists he0. }
      split_and!.
      { apply (hsend_out_gren h Cp Cq D i Ξ Ψout (pheld Σ p)); [exact Zi|intros o Ho'; apply HPd; by left|exact HPw|apply Hfwd|apply HDq|exact Ho]. }
      { rewrite gren_dom by done.
        apply (hsnd_fuse_open Cp Cq D D' h i b (dom Ψout) Ξ Ξ' (pheld Σ p)); [exact Zi|exact HPd|apply Hd|exact Hchp|apply HDc| | |exact ND| | |exact Hcap0|exact Hnx].
        * rewrite Eq1. apply union_subseteq_l.
        * apply HDq.
        * intros c Hcc. unfold D' in Hcc. by apply elem_of_difference in Hcc as [? _].
        * intros c Hcc Hnn. apply Lfw'. assert (c ∈ DS) as HDSc.
          { destruct (decide (c ∈ DS)) as [?|Nc]; [done|]. exfalso. apply Hnn. unfold D'. by apply elem_of_difference. }
          apply LDS in HDSc as (u & v & Hu & Eu & _). exists u. split; [left; by eapply elem_of_dom_2|done]. }
      2:{ (* the tickets of a sent held end of q and of its dual *)
        intros e0 en en' He0 Hed Eo Ep. destruct (gren_lookup_inv _ _ _ _ Eo) as (u & -> & Hu).
        assert (u ∈ dom Ψout) as Huf by (by eapply elem_of_dom_2).
        assert (u ∈ dom Ξ) as Hud.
        { apply (dom_hforget D) in Hed. rewrite gren_dom in Hed by apply HkΞ. apply elem_of_map in Hed as (u' & Eu & Hu').
          by rewrite (Zi u u' (HPw u Huf) (HPd u' (or_introl Hu')) Eu). }
        destruct (decide (ech u ∈ Cp)) as [HuC|HuC].
        * assert (∀ z, edual (h u) = h z → z ∈ dom Ξ' ∨ z ∈ dom Ψout → z = edual u) as Hz0.
          { intros z Ez Hzz. apply Zi; [destruct Hzz as [Hzz|Hzz]; [by apply HΞ'P|by apply HPw]| |by rewrite Hd, Ez].
            right. by rewrite ech_edual. }
          assert (∃ en'', (hview Ξ' ∪ Ψout) !! edual u = Some en'' ∧ en''.2.2 = en'.2.2) as (en'' & Ep' & Et).
          { apply lookup_union_Some_raw in Ep as [Ep|[Ep0 Ep]].
            - rewrite lookup_hview in Ep. destruct (hforget D' (gren h Ξ') !! edual (h u)) as [he|] eqn:Eh; [|done].
              injection Ep as <-. apply hforget_lookup_Some in Eh as (he0 & Eh & Hcc).
              destruct (gren_lookup_inv _ _ _ _ Eh) as (z & Ez & Hzz). rewrite (Hz0 z Ez (or_introl (elem_of_dom_2 _ _ _ Hzz))) in Hzz.
              exists he0.2. split; [apply lookup_union_Some_raw; left; by rewrite lookup_hview, Hzz|].
              destruct Hcc as [[_ ->]|(_ & _ & ->)]; done.
            - destruct (gren_lookup_inv _ _ _ _ Ep) as (z & Ez & Hzz). rewrite (Hz0 z Ez (or_intror (elem_of_dom_2 _ _ _ Hzz))) in Hzz.
              exists en'. split; [|done]. apply lookup_union_Some_raw. right. split; [|done].
              rewrite lookup_hview. destruct (Ξ' !! edual u) as [he|] eqn:Eh; [|done]. exfalso.
              apply (hghost_lookup_out _ _ _ _ _ Hg9) in Eh.
              2:{ apply not_elem_of_empty. }
              rewrite EΞ'2 in Eh. apply lookup_insert_Some in Eh as [[Eb _]|[_ Eh]].
              + apply Nb. by rewrite Eb, ech_edual.
              + apply map_lookup_filter_Some in Eh as [_ Hnn']. simpl in Hnn'. apply Hnn'. by eapply elem_of_dom_2. }
          rewrite <-Et. exact (Hts u en en'' HuC Hud Hu Ep').
        * assert (ech (h u) ∈ D) as HuD.
          { rewrite Eq1 in He0. simpl in He0. apply elem_of_union in He0 as [He0|He0]; [|done]. exfalso.
            apply elem_of_map in He0 as (c & Ec & Hcc). apply HuC. by rewrite (hd_chan u c (held_hd u Hud) Hcc Ec). }
          assert (u ∈ dom Σ) as HuΣ by (by destruct (held_pheld (Cp, M) Ξ u Hud)).
          pose proof Hed as Hed'. apply elem_of_dom in Hud as [[tu enu] Eu].
          assert (holds Ξ i u) as [enu' Eu'].
          { destruct (Hw u Huf) as [?|[Nd _]]; [done|]. exfalso. apply Nd. by eapply elem_of_dom_2. }
          rewrite Eu in Eu'. injection Eu' as -> <-.
          destruct (Ho u enu Eu Huf) as (Su & au & Eou & _). rewrite Hu in Eou. injection Eou as ->. simpl.
          destruct (Hpart u HuΣ HuD) as (v & T1 & z & T2 & Ev & Lu0 & Lvv & _ & Nvb).
          assert (v ∈ dom Σ) as HvΣ by (by eapply elem_of_dom_2).
          assert (ech v ∉ Cp) as HvC by (by apply HΣC).
          apply lookup_mproj_Some in Lvv as [fv Lvv]. apply lookup_hifc_Some in Lvv as [_ [tv Lvv]].
          assert (v ∈ dom Ξ) as Hvd by (by eapply elem_of_dom_2).
          assert (¬ idle enu.1.1) as Hlu.
          { apply elem_of_dom in Hed' as [he Eh]. apply hforget_lookup_Some in Eh as (he0 & Eh & [[ND0 _]|(_ & Hnn' & _)]); [done|].
            rewrite (gren_lookup h Ξ u _ HkΞ Eu) in Eh. by injection Eh as <-. }
          pose proof (HzN N HN u v _ _ HuD Ev Eu Lvv) as Pr. simpl in Pr.
          destruct Pr as [[Tq _]|[Iq _]]; [|done]. simpl in Tq.
          assert (en'.2.2 = fv.2) as ->; [|exact Tq].
          rewrite <-Ev in Ep. apply lookup_union_Some_raw in Ep as [Ep|[Ep0 Ep]].
          -- rewrite lookup_hview in Ep. destruct (hforget D' (gren h Ξ') !! h v) as [he|] eqn:Eh; [|done]. injection Ep as <-.
             apply hforget_lookup_Some in Eh as (he0 & Eh & Hcc).
             destruct (gren_lookup_inv _ _ _ _ Eh) as (z' & Ez & Hzz).
             assert (z' = v) as -> by (apply Zi; [apply HΞ'P; by eapply elem_of_dom_2|left; exact HvΣ|done]).
             destruct (Tk1 v he0 Hzz HvC) as (he1 & E1v & Et1). rewrite Lvv in E1v. injection E1v as <-.
             destruct Hcc as [[_ ->]|(_ & _ & ->)]; simpl in *; done.
          -- destruct (gren_lookup_inv _ _ _ _ Ep) as (z' & Ez & Hzz).
             assert (z' = v) as -> by (apply Zi; [apply HPw; by eapply elem_of_dom_2|left; exact HvΣ|done]).
             assert (v ∈ dom Ψout) as Hvf by (by eapply elem_of_dom_2).
             assert (holds Ξ i v) as [env Ev'] by (destruct (Hw v Hvf) as [?|[Nd _]]; [done|exfalso; by apply Nd]).
             rewrite Lvv in Ev'. injection Ev' as -> <-.
             destruct (Ho v _ Lvv Hvf) as (Sv & av & Eov & _). rewrite Hzz in Eov. by injection Eov as ->. }
      2:{ (* credits and tickets of a sent end q does not hold *)
        intros e0 en He0 Hn0 Eo. destruct (gren_lookup_inv _ _ _ _ Eo) as (u & -> & Hu).
        assert (u ∈ dom Ψout) as Huf by (by eapply elem_of_dom_2).
        destruct (Hw u Huf) as [[enu Eu]|[Nd Hc0]].
        - destruct (Ho u enu Eu Huf) as (Su & au & Eou & _ & Hau). rewrite Hu in Eou. injection Eou as ->. simpl.
          destruct (hk_cap (HokN N HN) u enu) as (_ & Cc1 & Cc2); [by rewrite lookup_hview, Eu|].
          split; [|done]. destruct Hau as [[_ ?]|Hau]; [done|]. eapply fle_trans; [apply flt_fle, Hau|done].
        - by apply (Hun u en Hc0 Nd Hu). }
      2:{ (* a sent end q does not hold is idle, or pairs its tickets with its dual *)
        intros e0 en He0 Hn0 Eo. destruct (gren_lookup_inv _ _ _ _ Eo) as (u & -> & Hu).
        assert (u ∈ dom Ψout) as Huf by (by eapply elem_of_dom_2).
        destruct (Hw u Huf) as [[enu Eu]|[Nd Hc0]].
        - assert (ech (h u) ∈ D ∧ idle enu.1.1) as [HuD Hiu].
          { apply not_elem_of_dom, hforget_lookup_None in Hn0 as [Hn0|(he & E & HK & Hi0)].
            - by rewrite (gren_lookup h Ξ u _ HkΞ Eu) in Hn0.
            - rewrite (gren_lookup h Ξ u _ HkΞ Eu) in E. by injection E as <-. }
          assert (ech u ∉ Cp) as NuC by (intros A; by apply (notD u A)).
          destruct (Ho u enu Eu Huf) as (Su & au & Eou & HSu & _). rewrite Hu in Eou. injection Eou as ->.
          left. simpl. by rewrite (HSu NuC).
        - destruct (Hupr u en Hc0 Nd Hu) as [Ii|Tp]; [by left|right]. intros en' Ep.
          assert (∀ z, edual (h u) = h z → z ∈ dom Ξ' ∨ z ∈ dom Ψout → z = edual u) as Hz0.
          { intros z Ez Hzz. apply Zi; [destruct Hzz as [Hzz|Hzz]; [by apply HΞ'P|by apply HPw]| |by rewrite Hd, Ez].
            right. by rewrite ech_edual. }
          assert (∃ en'', (hview Ξ' ∪ Ψout) !! edual u = Some en'' ∧ en''.2.2 = en'.2.2) as (en'' & Ep' & Et).
          { apply lookup_union_Some_raw in Ep as [Ep|[Ep0 Ep]].
            - rewrite lookup_hview in Ep. destruct (hforget D' (gren h Ξ') !! edual (h u)) as [he|] eqn:Eh; [|done].
              injection Ep as <-. apply hforget_lookup_Some in Eh as (he0 & Eh & Hcc).
              destruct (gren_lookup_inv _ _ _ _ Eh) as (z & Ez & Hzz). rewrite (Hz0 z Ez (or_introl (elem_of_dom_2 _ _ _ Hzz))) in Hzz.
              exists he0.2. split; [apply lookup_union_Some_raw; left; by rewrite lookup_hview, Hzz|].
              destruct Hcc as [[_ ->]|(_ & _ & ->)]; done.
            - destruct (gren_lookup_inv _ _ _ _ Ep) as (z & Ez & Hzz). rewrite (Hz0 z Ez (or_intror (elem_of_dom_2 _ _ _ Hzz))) in Hzz.
              exists en'. split; [|done]. apply lookup_union_Some_raw. right. split; [|done].
              rewrite lookup_hview. destruct (Ξ' !! edual u) as [he|] eqn:Eh; [|done]. exfalso.
              apply (hghost_lookup_out _ _ _ _ _ Hg9) in Eh.
              2:{ apply not_elem_of_empty. }
              rewrite EΞ'2 in Eh. apply lookup_insert_Some in Eh as [[Eb _]|[_ Eh]].
              + apply Nb. by rewrite Eb, ech_edual.
              + apply map_lookup_filter_Some in Eh as [_ Hnn']. simpl in Hnn'. apply Hnn'. by eapply elem_of_dom_2. }
          rewrite <-Et. exact (Tp en'' Ep'). }
      (* the ⊑-duality of the extruded ends and their staying duals *)
      assert (∀ u k v, ech u ∈ Cp → KE !! k = Some v → k = h (edual u) → Σe !! edual u = Some v) as GE.
      { intros u k v Hup E ->. apply LKE in E as (u' & Eu' & Hu').
        assert (u' = edual u) as -> by (apply Zi; [right; apply HΣep; by eapply elem_of_dom_2|right; by rewrite ech_edual|done]).
        done. }
      assert (∀ u k v, ech u ∈ Cp → KΘ !! k = Some v → k = h (edual u) → Θe !! edual u = Some v) as GΘ.
      { intros u k v Hup E ->. apply LKΘ in E as (u' & Eu' & Hu').
        assert (u' = edual u) as -> by (apply Zi; [right; apply HΘp; by eapply elem_of_dom_2|right; by rewrite ech_edual|done]).
        done. }
      intros e0 S1 y1 S2 y2 E1 E2. apply lookup_union_Some_raw in E1 as [E1|[E1n E1]].
      + apply LKΘ in E1 as (u & -> & Hu).
        assert (ech u ∈ Cp) as Hup by (apply HΘp; by eapply elem_of_dom_2).
        assert (ech (edual (h u)) ∉ D) as NDu by (rewrite ech_edual; by apply notD).
        rewrite <-Hd in E2, NDu. apply (Hdu u S1 y1 S2 y2 Hu).
        apply lookup_union_Some_raw in E2 as [E2|[E2n E2]].
        * apply lookup_union_Some_raw in E2 as [E2|[_ E2]].
          -- apply lookup_union_Some_l. by apply (GE u _ _ Hup E2).
          -- exfalso. apply NDu, CR. by eapply elem_of_dom_2.
        * apply lookup_union_Some_raw in E2 as [E2|[_ E2]].
          -- apply lookup_union_Some_raw. right. split; [|by apply (GΘ u _ _ Hup E2)].
             destruct (Σe !! edual u) as [v|] eqn:Ev; [|done]. exfalso.
             apply lookup_union_None in E2n as [E2n _]. assert (KE !! h (edual u) = Some v) as A by (apply LKE; eauto). by rewrite E2n in A.
          -- exfalso. apply NDu, CV. by eapply elem_of_dom_2.
      + apply LVD in E1 as ((u & -> & Hu) & HD).
        destruct (Lv u _ Hu) as [Lu Nub].
        destruct (Hpart u (elem_of_dom_2 _ _ _ Lu) HD) as (v & T1 & z & T2 & Ev & Lu' & Lv' & _ & Nvb).
        rewrite Lu in Lu'. injection Lu' as <- <-. rewrite <-Ev in E2.
        assert (Σ !! v = Some (S2, y2)) as LvS.
        { assert (ech (h v) ∈ D) as HDv by (by rewrite Ev, ech_edual).
          assert (∀ k (X : senv), ech k ∈ (set_map (gch h) Cp : gset chan) → ech k ∈ D → False) as Ncd.
          { intros k X A B. by apply (CDC (ech k)). }
          apply lookup_union_Some_raw in E2 as [E2|[_ E2]].
          - apply lookup_union_Some_raw in E2 as [E2|[_ E2]].
            + exfalso. apply (Ncd (h v) ∅); [apply CE; by eapply elem_of_dom_2|done].
            + apply LRP in E2 as ((t & Et & Ht) & _). apply Lr in Ht as [Ht _].
              replace v with t; [done|]. apply Zi; [left; by eapply elem_of_dom_2|left; by eapply elem_of_dom_2|done].
          - apply lookup_union_Some_raw in E2 as [E2|[_ E2]].
            + exfalso. apply (Ncd (h v) ∅); [apply CΘ; by eapply elem_of_dom_2|done].
            + apply LVD in E2 as ((t & Et & Ht) & _). apply Lv in Ht as [Ht _].
              replace v with t; [done|]. apply Zi; [left; by eapply elem_of_dom_2|left; by eapply elem_of_dom_2|done]. }
        apply lookup_mproj_Some in Lu as [fu Lu]. apply lookup_hifc_Some in Lu as [_ [tu Lu]].
        apply lookup_mproj_Some in LvS as [fv LvS]. apply lookup_hifc_Some in LvS as [_ [tv LvS]].
        destruct (HzN N HN u v _ _ HD Ev Lu LvS) as [[_ Hs0]|[I1 I2]]; [exact Hs0|]. simpl in I1, I2.
        apply ssub_idle; [by apply idle_dual_f|done].
    - assert (crel (CrelRename.hR h Ψout) w w') as Hcw.
      { revert Rw. apply crel_mono. intros o o' _ Hr Ho. apply Hr. rewrite <-Hfw in Ho.
        apply elem_of_union in Ho as [Ho|Ho]; [left; by apply DvΣ|right; right; by apply HΘp]. }
      destruct AV as [A0 A1]. split.
      + intros Hz0. apply (Vm_crel κ cm _ _ _ _ w); [done|done|by apply A0].
      + intros Hz0 j Hj Hj'. apply (Vm_crel κ cm _ _ _ _ w); [done|done|by apply A1].
    - rewrite (sscope_set _ _ _ _ O4).
      eapply (at_cost_transfer κ cm n Xs Xt _ _ Ξ' _ _ _ h D'); [done|done| | | |apply hcrel_refl|exact AP].
      + simpl. rewrite EΞ'. exact Fs1.
      + simpl. rewrite EΞ'. exact Gf.
      + apply hfz_of. intros N HN. unfold hidden in Hcnt. rewrite HN in Hcnt. destruct Hcnt as (_ & Hnx & _).
        destruct Hnx as (? & ? & ? & ? & ? & ? & ? & Ξ1 & Ξ2 & _ & _ & _ & HL1 & Hr2 & ->).
        apply (hdpairs_monoD h D); [unfold D'; set_solver|].
        apply (hdpairs_shD h D Ξ); [|exact (HzN N HN)].
        apply hshD_insert; [done|]. apply hshD_filter. eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ HL1)|].
        apply (hshD_hopen h D Cp (dom Ψout)); [intros o HD Hp; by apply (notD o Hp)|exact Hr2].
  Qed.
  Local Lemma fuse_ok_sub (Σ2 : senv) (C2 : gset chan) E2 (D' : gset chan) : dom Σ2 ⊆ dom Σ → C2 ⊆ Cp → D' ⊆ D →
    (∀ o1 o2, pheld Σ2 (C2, E2) o1 → pheld Σ2 (C2, E2) o2 → ech (h o1) ∈ D → h o2 = edual (h o1) →
      o2 = edual o1 ∨ ech (h o1) ∈ D') →
    dpairs D' (kren h Σ2) → fuse_ok h D' Σ2 (C2, E2).
  Proof.
    intros H1 H2 H3 Hpp Hdp'. destruct Hok as (A1 & A2 & A3 & A4 & A5).
    assert (∀ o, pheld Σ2 (C2, E2) o → pheld Σ p o) as Hph.
    { intros o [Ho|Ho]; [left; set_solver|right; simpl in Ho; set_solver]. }
    split_and!; [done| | |set_solver|done].
    - intros o1 o2 B1 B2. apply A2; by apply Hph.
    - intros o1 o2 B1 B2 E. destruct (A3 o1 o2 (Hph _ B1) (Hph _ B2) E) as [?|HD']; [by left|]. by apply Hpp.
  Qed.

  Local Lemma lvl_cost (X : mprel) m c W Ψ0 T0 p0 j :
    (∀ W Ψ T p, X W Ψ T p → Pm κ cm m W Ψ T p) →
    mat_cost_P m c (Pm κ cm) X W Ψ0 T0 p0 → ole (oadd j c) m → Pm κ cm j W Ψ0 T0 p0.
  Proof.
    intros XP [A0 A1] Hj. destruct (decide (c = 0)) as [->|Hz0].
    - eapply Pm_down; [rewrite oadd_0 in Hj; exact Hj|by apply XP, A0].
    - by apply A1.
  Qed.

  Local Lemma lvl_split jj : ole (oadd jj (c_give κ + c_take κ)) n →
    ole (oadd (oadd jj (c_take κ)) (c_give κ)) n ∧ olt ozero (oadd jj (c_take κ)) ∧
    ole (oadd jj (c_give κ)) (oadd jj (c_take κ)) ∧ ole (oadd jj (c_take κ)) (oadd jj (c_take κ)) ∧ olt jj n.
  Proof.
    intros Hjj. pose proof (c_take_pos κ) as Ht. pose proof (c_give_take κ) as Hgt. split_and!.
    - rewrite oadd_add. by rewrite Nat.add_comm.
    - apply (ole_trans_lt ozero jj); [done|]. apply (oadd_lt jj (c_take κ)); [lia|apply ole_refl].
    - by apply oadd_mono_r.
    - apply ole_refl.
    - apply (oadd_lt jj (c_give κ + c_take κ)); [lia|exact Hjj].
  Qed.
  Local Lemma self_close i j b b' e e1 e1' g g1 g1' :
    i ≠ j → M !! i = Some e → M !! j = Some g →
    tstep e (LSess (SClose b)) e1 → tstep g (LSess (SClose b')) g1 →
    crel R e1 e1' → crel R g1 g1' → b ∈ dom Σ → b' ∈ dom Σ → ech (h b) ∈ D → h b' = edual (h b) →
    ∃ Ξq', htau cm W1 (EvSync i j (SClose (h b))) (Cq, M') (Cq ∖ {[ech (h b)]}, <[j := g1']> (<[i := e1']> M'))
        Ξq Ξq' ∧
      ∀ jj, ole (oadd jj (c_give κ + c_take κ)) n →
        Pm κ cm jj W1 Ξq' T (Cq ∖ {[ech (h b)]}, <[j := g1']> (<[i := e1']> M')).
  Proof.
    intros Hij He Hg Hs1 Hs2 Hc1 Hc2 Hb Hb' HD Ebb.
    assert (ech b ∉ Cp) as Nb by (intros Hp; by apply (notD b Hp)).
    assert (ech b' ∉ Cp) as Nb' by (intros Hp; apply (notD b' Hp); by rewrite Ebb, ech_edual).
    assert (b ≠ b') as Nbb by (intros <-; apply (edual_ne (h b)); by rewrite <-Ebb).
    pose proof HC as (_ & _ & _ & _ & _ & _ & H4 & _).
    assert (istep (Cp, M) (EvOffer i (SClose b)) (Cp ∖ ∅, <[i := e1]> M)) as St1.
    { eapply p_act_session; [done|done|]. simpl. set_solver. }
    destruct (H4 _ _ _ St1) as (S0 & x & fm & Ξ1 & Lb & U0 & EΞ1 & Hcn1 & A1).
    assert (istep (Cp ∖ ∅, <[i := e1]> M) (EvOffer j (SClose b')) (Cp ∖ ∅ ∖ ∅, <[j := g1]> (<[i := e1]> M))) as St2.
    { eapply p_act_session; [by rewrite lookup_insert_ne|done|]. simpl. set_solver. }
    set (Σ2 := delete b' (delete b Σ)). set (D' := D ∖ {[ech (h b)]}).
    assert (mproj (hifc Cp Ξ1) = delete b Σ) as EΣ1.
    { simpl in EΞ1. by replace (Cp ∖ ∅) with Cp in EΞ1 by set_solver. }
    assert (∀ u, pheld Σ p u → ech (h u) = ech (h b) → u = b ∨ u = b') as Hon.
    { intros u Hu E. apply ech_eq in E as [E|E].
      - left. symmetry. apply hinj; [by left|done|done].
      - right. apply hinj; [done|by left|by rewrite Ebb, E, edual_edual]. }
    assert (∀ o, o ∈ dom Σ2 ↔ o ∈ dom Σ ∧ o ≠ b ∧ o ≠ b') as DΣ2.
    { intros o. unfold Σ2. rewrite !dom_delete_L. set_solver. }
    assert (qfuse h D' Σ2 (Cp, <[j := g1]> (<[i := e1]> M)) (Cq ∖ {[ech (h b)]}, <[j := g1']> (<[i := e1']> M'))) as Gf.
    { split_and!.
      + apply fuse_ok_sub.
        * intros o Ho. by apply DΣ2 in Ho as [? _].
        * done.
        * unfold D'. intros c Hc0. by apply elem_of_difference in Hc0 as [? _].
        * intros o1 o2 B1 B2 HD1 E. right. unfold D'. apply elem_of_difference. split; [done|].
          rewrite elem_of_singleton. intros E1.
          assert (pheld Σ p o1) as B1' by (destruct B1 as [B1|B1]; [left; by apply DΣ2 in B1 as [? _]|by right]).
          destruct B1 as [B1|B1]; [|apply (notD o1 B1); by rewrite E1]. apply DΣ2 in B1 as (_ & N1 & N2). by destruct (Hon o1 B1' E1).
        * intros o Ho. assert (ech o ∈ D ∧ ech o ≠ ech (h b)) as [HoD Hob] by (unfold D' in Ho; apply elem_of_difference in Ho as [A B]; rewrite elem_of_singleton in B; done).
          destruct (Hdp o HoD) as (T1 & z & T2 & K3 & K4 & Hs3). exists T1, z, T2.
          assert (∀ o'' v, kren h Σ !! o'' = Some v → ech o'' = ech o → kren h Σ2 !! o'' = Some v) as Hmv.
          { intros o'' v A Eo. destruct (kren_lookup_inv _ _ _ _ A) as (u & -> & Au).
            assert (u ≠ b ∧ u ≠ b') as [N1 N2].
            { split; intros ->; apply Hob; rewrite <-Eo; [done|by rewrite Ebb, ech_edual]. }
            apply kren_lookup; [apply (kinj_sub h Σ); [intros x0 Hx0; by apply DΣ2 in Hx0 as [? _]|apply Hk]|].
            unfold Σ2. by rewrite !lookup_delete_ne. }
          split_and!; [by apply Hmv|apply Hmv; [done|by rewrite ech_edual]|done].
      + simpl. rewrite Eq1. unfold D'.
        assert (ech (h b) ∉ (set_map (gch h) Cp : gset chan)) as Nbg by (intros A; by apply (HDc (ech (h b)))).
        apply set_eq. intros c. rewrite !elem_of_difference, !elem_of_union, !elem_of_difference, elem_of_singleton.
        split; [intros [[A|A] N]; [by left|by right]|intros [A|[A N]]; [split; [by left|intros ->; done]|split; [by right|done]]].
      + apply (mrel_mono_in R); [|apply mrel_insert; [apply mrel_insert; [apply Hr|done]|done]].
        intros e0 o o' _ _ Hoo' Ho. apply Hoo'. destruct Ho as [Ho|[Ho|Ho]];
          [left; by apply DΣ2 in Ho as [? _]|right; left; by apply DΣ2 in Ho as [? _]|by right; right]. }
    assert (fside D' Σ2 T (Cp, soup (<[j := g1]> (<[i := e1]> M)))) as Fs2.
    { split.
      + intros c Hc Hc'. apply (HC1 c Hc). apply chans_of_elem in Hc' as (o & Ho & <-). apply elem_of_chans_of.
        by apply DΣ2 in Ho as [? _].
      + destruct (proj2 Hs) as [HT Hpf]. split; [done|].
        intros o Ho Ho'. apply DΣ2 in Ho as [Ho _]. apply DΣ2 in Ho' as [Ho' _]. by apply (Hpf o). }
    destruct (cm_cases cm) as [Hcm|[N HN]].
    - exists (hlift Σq). split.
      + rewrite Hcm. simpl. rewrite mproj_hifc_hlift, EΣq0; [done|pose proof HCq as X; set_solver].
      + intros jj Hjj. destruct (lvl_split jj Hjj) as (L1 & L2 & L3 & L4 & L5).
        pose proof (lvl_cost Xs n _ _ _ _ _ _ HXP A1 L1) as P1.
        destruct (Pm_clauses κ cm _ _ _ _ _ L2 P1 W1 (wext_refl W1)) as (_ & _ & _ & _ & _ & _ & H4' & _).
        destruct (H4' _ _ _ St2) as (S0' & x' & fm' & Ξ2 & Lb' & U0' & EΞ2 & _ & A2).
        pose proof (lvl_cost (Pm κ cm (oadd jj (c_take κ))) _ _ _ _ _ _ _ (λ _ _ _ _ H, H) A2 L3) as P2.
        simpl in P2. rewrite ?difference_empty_L in P2.
        assert (mproj (hifc Cp Ξ2) = Σ2) as EΨ2.
        { simpl in EΞ2. replace (Cp ∖ ∅ ∖ ∅) with Cp in EΞ2 by set_solver.
          replace (Cp ∖ ∅) with Cp in EΞ2 by set_solver. by rewrite EΞ2, EΣ1. }
        apply (HL jj L5 W1 Ξ2 T (Cp, <[j := g1]> (<[i := e1]> M)) _ h D' (hlift Σq) P2).
        * simpl. rewrite EΨ2. exact Fs2.
        * simpl. rewrite EΨ2. exact Gf.
        * apply hfz_of. intros N HN. by rewrite Hcm in HN.
        * rewrite Hcm. simpl. rewrite mproj_hifc_hlift by (pose proof HCq as X; set_solver).
          rewrite hifc_hforget by (destruct Gf as (_ & E & _); simpl in E; rewrite E; apply union_subseteq_r).
          rewrite (mproj_hifc_fused h D' (Cp, <[j := g1]> (<[i := e1]> M)) Ξ2 (Cq ∖ {[ech (h b)]}));
            [|simpl; rewrite EΨ2; by destruct Gf|simpl; by destruct Gf as (_ & ? & _)].
          simpl. rewrite EΨ2. apply senv_eqv_of_eq.
          apply map_eq. intros o'. apply option_eq. intros v. rewrite !sdrop_lookup.
          assert (kinj h Σ2) as K2 by (apply (kinj_sub h Σ); [intros x0 Hx0; by apply DΣ2 in Hx0 as [? _]|apply Hk]).
          rewrite (kren_iff Σ2) by done. rewrite (kren_iff Σ) by apply Hk. split.
          -- intros [(u & -> & Lu) Nu]. unfold Σ2 in Lu. apply lookup_delete_Some in Lu as [N1 Lu].
            apply lookup_delete_Some in Lu as [N2 Lu]. split; [eauto|]. intros HD1. apply Nu. unfold D'.
            apply elem_of_difference. split; [done|]. rewrite elem_of_singleton. intros E.
            destruct (Hon u (or_introl (elem_of_dom_2 _ _ _ Lu)) E); congruence.
          -- intros [(u & -> & Lu) Nu]. assert (u ≠ b) as N1 by (intros ->; done).
            assert (u ≠ b') as N2 by (intros ->; apply Nu; by rewrite Ebb, ech_edual).
            split; [exists u; split; [done|unfold Σ2; by rewrite !lookup_delete_ne]|]. unfold D'. rewrite elem_of_difference, elem_of_singleton. tauto.
    - assert (istep (Cp, M) (EvOffer j (SClose b')) (Cp ∖ ∅, <[j := g1]> M)) as St1j.
      { eapply p_act_session; [done|done|]. simpl. set_solver. }
      destruct (H4 _ _ _ St1j) as (S0j & xj & fmj & Ξj & Lbj & U0j & _ & Hcnj & _).
      rewrite HN in Hcn1, Hcnj. cbn [cnt] in Hcn1, Hcnj.
      destruct Hcn1 as (? & (Ξa & Hhb & HLa & ->) & EΞ1a%hghost_empty). destruct Hcnj as (? & (Ξw & Hhb' & HLw & _) & _).
      assert (hpay j {[b']} Ξa) as Hpa.
      { apply (hpay_hlow_other i j {[b']} {[b]} Ξ Ξa); [done|exact (hpay_of_hlow _ _ _ _ HLw)|exact HLa]. }
      assert (kinj h Ξa) as Ka by (apply (kinj_mono h Ξ); [by rewrite (hlow_dom _ _ _ _ HLa)|apply HkΞ]).
      assert (b ∈ dom Ξa ∧ b' ∈ dom Ξa) as [Hba Hb'a].
      { rewrite (hlow_dom _ _ _ _ HLa). split; [by eapply holds_dom|by eapply holds_dom]. }
      set (Ξ2f := delete b' (hlmax j {[b']} Ξ1)).
      assert (Ξ2f = delete b (delete b' (hlmax j {[b']} Ξa))) as EΞ2f.
      { unfold Ξ2f. rewrite EΞ1a, hlmax_delete. apply delete_delete. }
      assert (mproj (hifc Cp Ξ2f) = Σ2) as EΨ2f.
      { unfold Ξ2f, Σ2. rewrite mproj_hifc_delete. f_equal. rewrite <-EΣ1. apply mproj_hifc_hfst_eq. apply hfst_hlmax. }
      assert (∀ u S0u xu fmu, hifc Cp Ξ !! u = Some ((S0u, xu), fmu) → unfoldS S0u = SEnd → holds Ξ i u ∨ holds Ξ j u →
        h u ∈ dom Ξq) as Hlv.
      { intros u S0u xu fmu Lu Uu Hu. apply lookup_hifc_Some in Lu as [_ [tu Lu]]. apply elem_of_dom.
        pose proof (gren_lookup h Ξ u _ HkΞ Lu) as G. destruct (decide (ech (h u) ∈ D)).
        - eexists. apply hforget_lookup_Some. eexists. split; [exact G|]. right. split_and!; [done| |done].
          simpl. by apply (idle_unfold_ne _ _ Uu).
        - eexists. rewrite hforget_lookup_ifc by done. exact G. }
      exists (hforget D' (gren h Ξ2f)). split.
      + rewrite HN. simpl. exists (hforget D' (gren h Ξ2f)). split; [|apply hrepoint_refl].
        exists (hforget D' (gren h Ξ2f)). split; [|apply hghost_refl].
        exists (hforget D (gren h Ξa)), (hforget D (gren h (hlmax j {[b']} Ξa))). split_and!.
        * apply holds_hforget_r; [by apply holds_gren; [apply HkΞ|]|]. by apply (Hlv b S0 x fm); [| |left].
        * rewrite <-Ebb. apply holds_hforget_r; [by apply holds_gren; [apply HkΞ|]|]. by apply (Hlv b' S0j xj fmj); [| |right].
        * apply hlow_hforget.
          replace ({[h b]} : gset cend) with (set_map h ({[b]} : gset cend) : gset cend) by (by rewrite set_map_singleton_L).
          apply hlow_grenX; [apply HkΞ| |done]. apply kinjX_sub; [apply HkΞ|]. apply holds_dom in Hhb. clear -Hhb. set_solver.
        * apply hlow_hforget.
          rewrite <-Ebb. replace ({[h b']} : gset cend) with (set_map h ({[b']} : gset cend) : gset cend) by (by rewrite set_map_singleton_L).
          apply hlow_grenX; [done| |by apply hlmax_hlow]. apply kinjX_sub; [done|]. clear -Hb'a. set_solver.
        * assert (kinj h (hlmax j {[b']} Ξa)) as Kx.
          { apply (kinj_mono h Ξa); [unfold hlmax; by rewrite dom_imap_some|done]. }
          assert (b' ∈ dom (hlmax j {[b']} Ξa)) as Hb'x by (unfold hlmax; by rewrite dom_imap_some).
          rewrite EΞ2f, gren_delete; [|apply (kinj_mono h (hlmax j {[b']} Ξa)); [rewrite dom_delete_L; set_solver|done]|].
          2:{ rewrite dom_delete_L. apply elem_of_difference. split; [unfold hlmax; by rewrite dom_imap_some|set_solver]. }
          rewrite gren_delete by done. rewrite Ebb. unfold D'. by rewrite !hforget_delete, hforget_minus_del.
      + intros jj Hjj. destruct (lvl_split jj Hjj) as (L1 & L2 & L3 & L4 & L5).
        pose proof (lvl_cost Xs n _ _ _ _ _ _ HXP A1 L1) as P1.
        destruct (Pm_clauses κ cm _ _ _ _ _ L2 P1 W1 (wext_refl W1)) as (_ & _ & Hk1 & _ & _ & _ & H4' & _).
        destruct (H4' _ _ _ St2) as (S0' & x' & fm' & Ξ2 & Lb' & U0' & EΞ2 & Hcn2 & A2).
        rewrite HN in Hk1, Hcn2. cbn [cnt] in Hk1, Hcn2. destruct Hcn2 as (? & (Ξb & _ & HLb & ->) & EΞ2b%hghost_empty).
        pose proof (lvl_cost (Pm κ cm (oadd jj (c_take κ))) _ _ _ _ _ _ _ (λ _ _ _ _ H, H) A2 L3) as P2.
        simpl in P2. rewrite ?difference_empty_L in P2.
        assert (Pm κ cm jj W1 Ξ2f T (Cp, <[j := g1]> (<[i := e1]> M))) as P2'.
        { rewrite HN in P2 |- *. apply (Pm_cup κ N jj W1 Ξ2); [|exact P2]. rewrite EΞ2b. apply hcup_delete.
          apply (hlmax_max j {[b']} Ξ1 Ξb); [|exact HLb].
          intros o he E. destruct (hk_cap Hk1 o he.2) as (C1 & C2 & _); [unfold hview; by rewrite lookup_fmap, E|done]. }
        apply (HL jj L5 W1 Ξ2f T (Cp, <[j := g1]> (<[i := e1]> M)) _ h D' (hforget D' (gren h Ξ2f)) P2').
        * simpl. rewrite EΨ2f. exact Fs2.
        * simpl. rewrite EΨ2f. exact Gf.
        * apply hfz_of. intros N' HN'. rewrite HN in HN'. injection HN' as <-.
          apply (hdpairs_monoD h D); [unfold D'; set_solver|].
          apply (hdpairs_shD h D Ξ); [|exact (HzN N HN)].
          rewrite EΞ2f. apply hshD_delete, hshD_delete. eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ HLa)|apply hshD_hlmax].
        * apply hcrel_refl.
  Qed.


  (** The two ends of a channel of D move on together. *)
  (** The two new entries of a fused pair make a pair. *)
  Local Lemma hdpairs_insert_pair (X : held) b b' eb eb' : kinj h X → b ∈ dom X → b' ∈ dom X →
    h b' = edual (h b) → hdpairs h D X → mpairi eb.2 eb'.2 → hdpairs h D (<[b := eb]> (<[b' := eb']> X)).
  Proof.
    intros Hk Hb Hb' Ebb H Hp o o' he he' HD Eo F1 F2.
    assert (b ≠ b') as Nbb by (intros <-; apply (edual_ne (h b)); by rewrite <-Ebb).
    assert (∀ u, u ∈ dom (<[b := eb]> (<[b' := eb']> X)) → u ∈ dom X) as Hd by (intros u; rewrite !dom_insert_L; set_solver).
    assert (∀ u v, u ∈ dom X → v ∈ dom X → h u = h v → u = v) as Hi.
    { intros u v [? Hu]%elem_of_dom [? Hv]%elem_of_dom E. exact (Hk u v _ _ Hu Hv E). }
    pose proof (Hd o (elem_of_dom_2 _ _ _ F1)) as Ho. pose proof (Hd o' (elem_of_dom_2 _ _ _ F2)) as Ho'.
    destruct (decide (o = b)) as [->|N1].
    - rewrite lookup_insert_eq in F1. injection F1 as <-.
      assert (o' = b') as -> by (apply Hi; [done|done|by rewrite Eo, Ebb]).
      rewrite lookup_insert_ne, lookup_insert_eq in F2 by done. by injection F2 as <-.
    - rewrite lookup_insert_ne in F1 by (by apply not_eq_sym). destruct (decide (o = b')) as [->|N2].
      + rewrite lookup_insert_eq in F1. injection F1 as <-.
        assert (o' = b) as -> by (apply Hi; [done|done|by rewrite Eo, Ebb, edual_edual]).
        rewrite lookup_insert_eq in F2. injection F2 as <-. by apply mpairi_sym.
      + rewrite lookup_insert_ne in F1 by (by apply not_eq_sym).
        assert (o' ≠ b) as N3.
        { intros ->. apply N2. apply Hi; [done|done|]. rewrite Ebb, Eo. by rewrite edual_edual. }
        assert (o' ≠ b') as N4.
        { intros ->. apply N1. apply Hi; [done|done|]. apply edual_inj. by rewrite <-Eo, Ebb. }
        rewrite !lookup_insert_ne in F2 by (by apply not_eq_sym). exact (H o o' he he' HD Eo F1 F2).
  Qed.

  Local Lemma pair_update b b' S S' z E M0 M0' : b ∈ dom Σ → b' ∈ dom Σ → ech (h b) ∈ D → h b' = edual (h b) →
    sdual S S' → mrel R M0 M0' →
    fside D (<[b' := (S', z‾)]> (<[b := (S, z)]> Σ)) T (Cp, E) ∧
    qfuse h D (<[b' := (S', z‾)]> (<[b := (S, z)]> Σ)) (Cp, M0) (Cq, M0') ∧
    sdrop D (kren h (<[b' := (S', z‾)]> (<[b := (S, z)]> Σ))) = Σq.
  Proof.
    intros Hb Hb' HD Ebb Hsd Hr. set (Σ2 := <[b' := (S', z‾)]> (<[b := (S, z)]> Σ)).
    assert (b ≠ b') as Nbb by (intros <-; apply (edual_ne (h b)); by rewrite <-Ebb).
    assert (dom Σ2 = dom Σ) as DΣ2.
    { unfold Σ2. rewrite !dom_insert_L. apply set_eq. intros o. rewrite !elem_of_union, !elem_of_singleton. naive_solver. }
    assert (kinj h Σ2) as K2 by (apply (kinj_sub h Σ); [by rewrite DΣ2|apply Hk]).
    assert (∀ u, u ≠ b → u ≠ b' → Σ2 !! u = Σ !! u) as LΣ2 by (intros u N1 N2; unfold Σ2; by rewrite !lookup_insert_ne).
    assert (∀ u, u ∈ dom Σ → ech (h u) = ech (h b) → u = b ∨ u = b') as Hon.
    { intros u Hu E0. apply ech_eq in E0 as [E0|E0].
      - left. symmetry. apply hinj; [by left|by left|done].
      - right. apply hinj; [by left|by left|by rewrite Ebb, E0, edual_edual]. }
    split_and!.
    - split; [simpl; intros c Hc Hc'; apply (HC1 c Hc); unfold chans_of in *; by rewrite <-DΣ2|].
      destruct (proj2 Hs) as [HT Hpf]. split; [done|]. intros o. rewrite DΣ2. apply Hpf.
    - split_and!; [|apply Eq1|].
      + apply fuse_ok_sub; [by rewrite DΣ2|done|done|by intros; right|].
        intros o Ho. destruct (Hdp o Ho) as (T1 & y & T2 & K3 & K4 & Hs3).
        destruct (kren_lookup_inv _ _ _ _ K3) as (u & -> & Lu).
        destruct (kren_lookup_inv _ _ _ _ K4) as (w & Ew & Lw).
        destruct (decide (ech (h u) = ech (h b))) as [E0|E0].
        * assert (u = b ∨ u = b') as [->| ->] by (apply Hon; [by eapply elem_of_dom_2|done]).
          -- exists S, z, S'. rewrite <-Ebb. split_and!; [|apply kren_lookup; [done|unfold Σ2; apply lookup_insert_eq]|done].
             apply kren_lookup; [done|]. unfold Σ2. rewrite lookup_insert_ne by done. apply lookup_insert_eq.
          -- exists S', z‾, S. rewrite pt_dual_dual, Ebb, edual_edual. split_and!; [| |by apply sdual_sym].
             ++ rewrite <-Ebb. apply kren_lookup; [done|]. apply lookup_insert_eq.
             ++ apply kren_lookup; [done|]. unfold Σ2. rewrite lookup_insert_ne by done. apply lookup_insert_eq.
        * exists T1, y, T2. assert (u ≠ b ∧ u ≠ b') as [N1 N2].
          { split; intros ->; apply E0; [done|by rewrite Ebb, ech_edual]. }
          assert (w ≠ b ∧ w ≠ b') as [N3 N4].
          { split; intros ->; apply E0; rewrite <-(ech_edual (h u)), Ew; [done|by rewrite Ebb, ech_edual]. }
          split_and!; [apply kren_lookup; [done|by rewrite LΣ2]|rewrite Ew; apply kren_lookup; [done|by rewrite LΣ2]|done].
      + apply (mrel_mono_in R); [|done]. intros e0 o o' _ _ Hoo' Ho. apply Hoo'.
        by rewrite <-!DΣ2.
    - apply map_eq. intros o'. apply option_eq. intros v. rewrite !sdrop_lookup, (kren_iff Σ2), (kren_iff Σ) by (done || apply Hk).
      split.
      + intros [(u & -> & Lu) N]. assert (u ≠ b ∧ u ≠ b') as [N1 N2].
        { split; intros ->; apply N; [done|by rewrite Ebb, ech_edual]. }
        rewrite LΣ2 in Lu by done. eauto.
      + intros [(u & -> & Lu) N]. assert (u ≠ b ∧ u ≠ b') as [N1 N2].
        { split; intros ->; apply N; [done|by rewrite Ebb, ech_edual]. }
        split; [exists u; by rewrite LΣ2|done].
  Qed.

  (** A select on one end of a channel of D and a branch on the other. *)
  Local Lemma self_choice i j b b' k e e1 e1' g g1 g1' :
    i ≠ j → M !! i = Some e → M !! j = Some g →
    tstep e (LSess (SSel b k)) e1 → tstep g (LSess (SBra b' k)) g1 →
    crel R e1 e1' → crel R g1 g1' → b ∈ dom Σ → b' ∈ dom Σ → ech (h b) ∈ D → h b' = edual (h b) →
    ∃ Ξq', htau cm W1 (EvSync i j (SSel (h b) k)) (Cq, M') (Cq, <[j := g1']> (<[i := e1']> M')) Ξq Ξq' ∧
      ∀ jj, ole (oadd jj (c_give κ + c_take κ)) n →
        Pm κ cm jj W1 Ξq' T (Cq, <[j := g1']> (<[i := e1']> M')).
  Proof.
    intros Hij He Hg Hs1 Hs2 Hc1 Hc2 Hb Hb' HD Ebb.
    assert (ech b ∉ Cp) as Nb by (intros Hp; by apply (notD b Hp)).
    assert (ech b' ∉ Cp) as Nb' by (intros Hp; apply (notD b' Hp); by rewrite Ebb, ech_edual).
    assert (b ≠ b') as Nbb by (intros <-; apply (edual_ne (h b)); by rewrite <-Ebb).
    pose proof HC as (_ & _ & _ & _ & _ & _ & _ & H5 & H6 & _).
    assert (istep (Cp, M) (EvOffer i (SSel b k)) (Cp ∖ ∅, <[i := e1]> M)) as St1.
    { eapply p_act_session; [done|done|]. simpl. intros c A B. apply elem_of_singleton in A as ->. done. }
    destruct (H5 _ _ _ _ St1) as (S0 & x & fm & S1 & S2 & Ξ1 & LbΨ & U0 & EΞ1 & Hcn1 & A1).
    assert (istep (Cp, M) (EvOffer j (SBra b' k)) (Cp ∖ ∅, <[j := g1]> M)) as St1j.
    { eapply p_act_session; [done|done|]. simpl. intros c A B. apply elem_of_singleton in A as ->. done. }
    destruct (H6 _ _ _ _ St1j) as (S0' & x' & fm' & S1' & S2' & Ξj & LbΨj & U0' & _ & Hcnj & _).
    assert (istep (Cp ∖ ∅, <[i := e1]> M) (EvOffer j (SBra b' k)) (Cp ∖ ∅ ∖ ∅, <[j := g1]> (<[i := e1]> M))) as St2.
    { eapply p_act_session; [by rewrite lookup_insert_ne|done|]. simpl. rewrite ?difference_empty_L.
      intros c A B. apply elem_of_singleton in A as ->. done. }
    simpl in EΞ1. replace (Cp ∖ ∅) with Cp in EΞ1 by set_solver.
    assert (Σ !! b = Some (S0, x)) as Lb by (apply lookup_mproj_Some; eauto).
    assert (Σ !! b' = Some (S0', x')) as Lb' by (apply lookup_mproj_Some; eauto).
    destruct (Hdp (h b) HD) as (T1 & y & T2 & K3 & K4 & Hs3).
    apply (kren_lookup_held h Σ b) in K3; [|apply Hk|done]. rewrite Lb in K3. injection K3 as <- <-.
    rewrite <-Ebb in K4. apply (kren_lookup_held h Σ b') in K4; [|apply Hk|done]. rewrite Lb' in K4. injection K4 as <- ->.
    destruct (sdual_plus _ _ _ _ Hs3 U0) as (S1'' & S2'' & U1 & Hd1 & Hd2).
    rewrite U0' in U1. injection U1 as <- <-.
    destruct (pair_update b b' (bsel k S1 S2) (bsel k S1' S2') (sel_pt x k) (soup (<[j := g1]> (<[i := e1]> M)))
      (<[j := g1]> (<[i := e1]> M)) (<[j := g1']> (<[i := e1']> M'))) as (F & G & EΣ); try done;
      [by apply sdual_bsel|apply mrel_insert; [apply mrel_insert; [apply Hr|done]|done]|].
    set (Σ2 := <[b' := (bsel k S1' S2', (sel_pt x k)‾)]> (<[b := (bsel k S1 S2, sel_pt x k)]> Σ)) in *.
    (* p''s interface after the branch, at any level *)
    assert (∀ S0'' x'' fm'' S1''' S2''' Ξ2, hifc Cp Ξ1 !! b' = Some ((S0'', x''), fm'') →
      unfoldS S0'' = SWith S1''' S2''' →
      mproj (hifc Cp Ξ2) = <[b' := (bsel k S1''' S2''', bra_pt x'' k)]> (mproj (hifc Cp Ξ1)) →
      mproj (hifc Cp Ξ2) = Σ2) as EΣ2.
    { intros S0'' x'' fm'' S1''' S2''' Ξ2 L2 U2 E2.
      assert (mproj (hifc Cp Ξ1) !! b' = Some (S0'', x'')) as L2' by (apply lookup_mproj_Some; eauto).
      rewrite EΞ1, lookup_insert_ne, Lb' in L2' by done. injection L2' as <- <-.
      rewrite U0' in U2. injection U2 as <- <-. rewrite E2, EΞ1. unfold Σ2. by rewrite <-sel_bra_pt. }
    destruct (cm_cases cm) as [Hcm|[N HN]].
    - exists (hlift Σq). split.
      + rewrite Hcm. simpl. rewrite mproj_hifc_hlift, EΣq0; [done|apply HCq].
      + intros jj Hjj. destruct (lvl_split jj Hjj) as (L1 & L2 & L3 & L4 & L5).
        pose proof (lvl_cost Xs n _ _ _ _ _ _ HXP A1 L1) as P1.
        destruct (Pm_clauses κ cm _ _ _ _ _ L2 P1 W1 (wext_refl W1)) as (_ & _ & _ & _ & _ & _ & _ & _ & H6' & _).
        destruct (H6' _ _ _ _ St2) as (S0'' & x'' & fm'' & S1''' & S2''' & Ξ2 & LbΨ' & U2 & EΞ2 & _ & A2).
        pose proof (lvl_cost (Pm κ cm (oadd jj (c_take κ))) _ _ _ _ _ _ _ (λ _ _ _ _ H, H) A2 L4) as P2.
        simpl in P2. rewrite ?difference_empty_L in P2.
        simpl in EΞ2, LbΨ'. replace (Cp ∖ ∅ ∖ ∅) with Cp in EΞ2 by set_solver.
        replace (Cp ∖ ∅) with Cp in EΞ2, LbΨ' by set_solver.
        pose proof (EΣ2 _ _ _ _ _ _ LbΨ' U2 EΞ2) as E2.
        apply (HL jj L5 W1 Ξ2 T (Cp, <[j := g1]> (<[i := e1]> M)) _ h D (hlift Σq) P2).
        * simpl. rewrite E2. exact F.
        * simpl. rewrite E2. exact G.
        * apply hfz_of. intros N HN. by rewrite Hcm in HN.
        * rewrite Hcm. simpl. rewrite mproj_hifc_hlift by apply HCq.
          rewrite hifc_hforget by apply HDq.
          rewrite (mproj_hifc_fused h D (Cp, <[j := g1]> (<[i := e1]> M)) Ξ2 Cq);
            [|simpl; rewrite E2; by destruct G|simpl; by destruct G as (_ & ? & _)].
          simpl. rewrite E2, EΣ. apply senv_eqv_refl.
    - rewrite HN in Hcn1, Hcnj. cbn [cnt] in Hcn1, Hcnj.
      destruct Hcn1 as (? & (S0i & xi & ai & mi & S1i & S2i & Ξa & Ebi & Ui & HLa & ->) & EΞ1a%hghost_empty).
      destruct Hcnj as (? & (S0j & xj & aj & mj & S1j & S2j & Ξw & Ebj & Uj & HLw & _) & _).
      assert (S0i = S0 ∧ xi = x) as [-> ->].
      { apply lookup_hifc_Some in LbΨ as [_ [t L]]. rewrite Ebi in L. by injection L as -> -> -> _. }
      rewrite U0 in Ui. injection Ui as <- <-.
      assert (S0j = S0' ∧ xj = (x‾)) as [-> ->].
      { apply lookup_hifc_Some in LbΨj as [_ [t L]]. rewrite Ebj in L. by injection L as -> -> -> _. }
      rewrite U0' in Uj. injection Uj as <- <-.
      assert (hpay j {[b']} Ξa) as Hpa.
      { apply (hpay_hlow_other i j {[b']} {[b]} Ξ Ξa); [done|exact (hpay_of_hlow _ _ _ _ HLw)|exact HLa]. }
      assert (kinj h Ξa) as Ka by (apply (kinj_mono h Ξ); [by rewrite (hlow_dom _ _ _ _ HLa)|apply HkΞ]).
      assert (Ξa !! b' = Some (j, ((S0', (x‾)), (aj, mj)))) as Eaj.
      { destruct HLa as (_ & Hk' & _). apply (Hk' b' _ Ebj). left. simpl. done. }
      set (eb := (i, ((bsel k S1 S2, sel_pt x k), (mi.1, mi)))).
      set (eb' := (j, ((bsel k S1' S2', bra_pt (x‾) k), (mj.1, mj)))).
      set (Ξ2f := <[b' := eb']> (hlmax j {[b']} Ξ1)).
      assert (Ξ2f = <[b := eb]> (<[b' := eb']> (hlmax j {[b']} Ξa))) as EΞ2f.
      { unfold Ξ2f. rewrite EΞ1a, hlmax_insert_other by (simpl; done). by rewrite insert_insert_ne by done. }
      assert (mproj (hifc Cp Ξ2f) = Σ2) as EΨ2f.
      { apply (EΣ2 S0' (x‾) (aj, mj) S1' S2'); [|done|].
        - apply lookup_hifc_Some. split; [done|]. exists j. rewrite EΞ1a, lookup_insert_ne by done. exact Eaj.
        - unfold Ξ2f, eb'. apply map_eq. intros o. rewrite lookup_mproj_hifc.
          destruct (decide (o = b')) as [->|No].
          + rewrite decide_False by done. rewrite lookup_insert_eq, lookup_hfst, lookup_insert_eq. done.
          + rewrite lookup_insert_ne by (by apply not_eq_sym). rewrite lookup_hfst, lookup_insert_ne by (by apply not_eq_sym).
            rewrite <-lookup_hfst, hfst_hlmax, lookup_mproj_hifc. done. }
      assert (mpair ((S0, x), (ai, mi)) ((S0', x‾), (aj, mj))) as Pbb.
      { apply mpairi_live; [exact (HzN N HN b b' _ _ HD Ebb Ebi Ebj)|]. simpl. by apply (idle_unfold_ne _ _ U0). }
      pose proof (mpair_choice S0 x ai mi S1 S2 S0' (x‾) aj mj S1' S2' k (sel_pt x k) (bra_pt (x‾) k) Pbb U0 U0') as Pbb'.
      pose proof (mpair_idle _ _ Pbb') as Iee. simpl in Iee.
      assert (¬ idle S0) as HlS0 by (by apply (idle_unfold_ne _ _ U0)).
      assert (¬ idle S0') as HlS0'.
      { rewrite <-(mpair_idle _ _ Pbb). done. }
      assert (kinj h (hlmax j {[b']} Ξa)) as Kx.
      { apply (kinj_mono h Ξa); [unfold hlmax; by rewrite dom_imap_some|done]. }
      assert (gren h Ξ2f = <[h b := eb]> (<[edual (h b) := eb']> (gren h (hlmax j {[b']} Ξa)))) as EG2.
      { rewrite EΞ2f. rewrite gren_insert; [|].
        -- rewrite gren_insert; [by rewrite Ebb|].
           apply (kinj_mono h Ξa); [|done]. rewrite dom_insert_L. unfold hlmax. rewrite dom_imap_some.
           apply elem_of_dom_2 in Eaj. intros u [->%elem_of_singleton|Hu]%elem_of_union; done.
        -- apply (kinj_mono h Ξa); [|done]. rewrite !dom_insert_L. unfold hlmax. rewrite dom_imap_some.
           apply elem_of_dom_2 in Eaj, Ebi. rewrite <-(hlow_dom _ _ _ _ HLa) in Ebi. intros u Hu. rewrite !elem_of_union, !elem_of_singleton in Hu. destruct Hu as [->|[->|Hu]]; done. }
      set (Ξqb := hforget D (gren h (hlmax j {[b']} Ξa))).
      set (Y := <[h b := (i, ((sres, sel_pt x k), (mi.1, mi)))]> (<[edual (h b) := (j, ((sres, bra_pt (x‾) k), (mj.1, mj)))]> Ξqb)).
      assert (Relation.hrel Cq Y (hforget D (gren h Ξ2f))) as HrY.
      { rewrite EG2. unfold eb, eb'. destruct (decide (idle (bsel k S1 S2))) as [Hi|Hi].
        - exists {[ech (h b)]}. split; [apply elem_of_subseteq_singleton, HDq, HD|].
          rewrite hforget_insert_idle by done. rewrite hforget_insert_idle by (first [by rewrite ech_edual|by apply Iee]).
          fold Ξqb. apply map_eq. intros o. rewrite map_lookup_filter. unfold Y.
          destruct (decide (o = h b)) as [->|N1]; [rewrite lookup_delete_eq, lookup_insert_eq; simpl; by rewrite option_guard_False by set_solver|].
          rewrite lookup_delete_ne, lookup_insert_ne by done.
          destruct (decide (o = edual (h b))) as [->|N2]; [rewrite lookup_delete_eq, lookup_insert_eq; simpl; rewrite option_guard_False; [done|rewrite ech_edual; set_solver]|].
          rewrite lookup_delete_ne, lookup_insert_ne by done. destruct (Ξqb !! o); simpl; [|done].
          rewrite option_guard_True; [done|]. simpl. rewrite not_elem_of_singleton. intros E. symmetry in E.
          apply ech_eq in E as [E|E]; [by apply N1|by apply N2].
        - rewrite hforget_insert_live by done. rewrite hforget_insert_live by (first [by rewrite ech_edual|by rewrite <-Iee]).
          apply hrel_refl. }
      exists (hforget D (gren h Ξ2f)). split.
      + rewrite HN. simpl. exists (hforget D (gren h Ξ2f)). split; [|apply hrepoint_refl].
        exists Y. split; [|exact HrY].
        exists sres, x, ai, mi, sres, (x‾), aj, mj, (hforget D (gren h Ξa)), Ξqb. split_and!.
        * apply hforget_lookup_Some. eexists. split; [by apply gren_lookup; [apply HkΞ|]|]. right. by split_and!.
        * rewrite <-Ebb. apply hforget_lookup_Some. eexists. split; [by apply gren_lookup; [apply HkΞ|]|].
          right. split_and!; [by rewrite Ebb, ech_edual|done|done].
        * apply hlow_hforget.
          replace ({[h b]} : gset cend) with (set_map h ({[b]} : gset cend) : gset cend) by (by rewrite set_map_singleton_L).
          apply hlow_grenX; [apply HkΞ| |done]. apply kinjX_sub; [apply HkΞ|]. intros u ->%elem_of_singleton. by eapply elem_of_dom_2.
        * apply hlow_hforget. rewrite <-Ebb.
          replace ({[h b']} : gset cend) with (set_map h ({[b']} : gset cend) : gset cend) by (by rewrite set_map_singleton_L).
          apply hlow_grenX; [done| |by apply hlmax_hlow]. apply kinjX_sub; [done|]. intros u ->%elem_of_singleton. by eapply elem_of_dom_2.
        * reflexivity.
      + intros jj Hjj. destruct (lvl_split jj Hjj) as (L1 & L2 & L3 & L4 & L5).
        pose proof (lvl_cost Xs n _ _ _ _ _ _ HXP A1 L1) as P1.
        destruct (Pm_clauses κ cm _ _ _ _ _ L2 P1 W1 (wext_refl W1)) as (_ & _ & Hk1 & _ & _ & _ & _ & _ & H6' & _).
        destruct (H6' _ _ _ _ St2) as (S0'' & x'' & fm'' & S1''' & S2''' & Ξ2 & LbΨ' & U2 & EΞ2 & Hcn2 & A2).
        rewrite HN in Hk1, Hcn2. cbn [cnt] in Hk1, Hcn2.
        destruct Hcn2 as (? & (S0b & xb & ab & mb & S1b & S2b & Ξb & Ebb' & Ub & HLb & ->) & EΞ2b%hghost_empty).
        assert (Ξ1 !! b' = Some (j, ((S0', (x‾)), (aj, mj)))) as E1j by (rewrite EΞ1a, lookup_insert_ne by done; exact Eaj).
        rewrite E1j in Ebb'. injection Ebb' as <- <- <- <-. rewrite U0' in Ub. injection Ub as <- <-.
        pose proof (lvl_cost (Pm κ cm (oadd jj (c_take κ))) _ _ _ _ _ _ _ (λ _ _ _ _ H, H) A2 L4) as P2.
        simpl in P2. rewrite ?difference_empty_L in P2.
        assert (Pm κ cm jj W1 Ξ2f T (Cp, <[j := g1]> (<[i := e1]> M))) as P2'.
        { rewrite HN in P2 |- *. apply (Pm_cup κ N jj W1 Ξ2); [|exact P2]. rewrite EΞ2b. apply hcup_insert.
          apply (hlmax_max j {[b']} Ξ1 Ξb); [|exact HLb].
          intros o he E. destruct (hk_cap Hk1 o he.2) as (C1 & C2 & _); [unfold hview; by rewrite lookup_fmap, E|done]. }
        apply (HL jj L5 W1 Ξ2f T (Cp, <[j := g1]> (<[i := e1]> M)) _ h D (hforget D (gren h Ξ2f)) P2').
        * simpl. rewrite EΨ2f. exact F.
        * simpl. rewrite EΨ2f. exact G.
        * apply hfz_of. intros N' HN'. rewrite HN in HN'. injection HN' as <-.
          rewrite EΞ2f. apply hdpairs_insert_pair.
          -- apply (kinj_mono h Ξa); [unfold hlmax; by rewrite dom_imap_some|done].
          -- unfold hlmax. rewrite dom_imap_some, (hlow_dom _ _ _ _ HLa). by eapply elem_of_dom_2.
          -- unfold hlmax. rewrite dom_imap_some. by eapply elem_of_dom_2.
          -- done.
          -- apply (hdpairs_shD h D Ξ); [|exact (HzN N HN)].
             eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ HLa)|apply hshD_hlmax].
          -- left. exact Pbb'.
        * apply hcrel_refl.
  Qed.
  Local Lemma self_msg i j b b' w e e1 e1' g g1 g1' : cm = None →
    i ≠ j → M !! i = Some e → M !! j = Some g →
    tstep e (LSess (SSend b w)) e1 → tstep g (LSess (SRecv b' w)) g1 →
    crel R e1 e1' → crel R g1 g1' → b ∈ dom Σ → b' ∈ dom Σ → ech (h b) ∈ D → h b' = edual (h b) →
    ∀ jj, ole (oadd jj (c_give κ + c_take κ)) n →
      Pm κ cm jj W1 (hlift Σq) T (Cq, <[j := g1']> (<[i := e1']> M')).
  Proof.
    intros Hcm Hij He Hg Hs1 Hs2 Hc1 Hc2 Hb Hb' HD Ebb jj Hjj.
    destruct (lvl_split jj Hjj) as (L1 & L2 & L3 & L4 & L5).
    assert (ech b ∉ Cp) as Nb by (intros Hp; by apply (notD b Hp)).
    assert (ech b' ∉ Cp) as Nb' by (intros Hp; apply (notD b' Hp); by rewrite Ebb, ech_edual).
    assert (b ≠ b') as Nbb by (intros <-; apply (edual_ne (h b)); by rewrite <-Ebb).
    assert (D ≠ ∅) as HDne by (intros E0; rewrite E0 in HD; by apply not_elem_of_empty in HD).
    destruct (proj2 Hs) as [HT Hpf].
    pose proof HC as (_ & _ & _ & _ & H2 & _).
    assert (istep (Cp, M) (EvOffer i (SSend b w)) (Cp ∖ fchans w, <[i := e1]> M)) as St1.
    { eapply p_act_session; [done|done|]. simpl. intros c A B. apply elem_of_singleton in A as ->. done. }
    destruct (H2 _ _ _ _ St1)
      as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ1 & LbΨ & U0 & DvrΨ & EdelΨ & HΘe & Hss & EΨout & EΞ1 & Hcnt & AV & AP).
    change ((Cp, M).1) with Cp in *.
    pose proof (send_exact_hifc _ _ _ _ _ _ _ EdelΨ EΨout HΘe) as HΘx.
    rewrite (sscope_set _ _ _ _ HΘx) in EΞ1, AP. simpl in EΞ1.
    set (Σv := mproj Ψv) in *. set (Σr := mproj Ψr) in *.
    assert (Σ !! b = Some (S0, x)) as Lb by (apply lookup_mproj_Some; eauto).
    assert (Σv ##ₘ Σr) as Dvr by (by apply mdisj).
    assert (delete b Σ = Σv ∪ Σr) as Edel by (by rewrite <-mproj_delete, EdelΨ, mproj_union).
    pose proof (lvl_cost Xs n _ _ _ _ _ _ HXP AP L1) as P1.
    destruct (Pm_clauses κ cm _ _ _ _ _ L2 P1 W1 (wext_refl W1)) as (_ & _ & _ & _ & _ & H3' & _).
    assert (istep (Cp ∖ mchans (dom Ψout), <[i := e1]> M) (EvOffer j (SRecv b' w)) ((Cp ∖ mchans (dom Ψout)) ∖ ∅, <[j := g1]> (<[i := e1]> M))) as St2.
    { eapply p_act_session; [by rewrite lookup_insert_ne|done|]. simpl.
      intros c A B. apply elem_of_singleton in A as ->. apply elem_of_difference in B as [? _]. done. }
    destruct (H3' _ _ _ _ St2) as (S0' & x' & fm' & m' & U' & S' & LbΨ' & U0' & ARX & AR).
    simpl in LbΨ'.
    assert ((Σr ∪ Σe) !! b' = Some (S0', x')) as Lb'.
    { assert (mproj (hifc (Cp ∖ mchans (dom Ψout)) Ξ1) !! b' = Some (S0', x')) as A by (apply lookup_mproj_Some; eauto).
      rewrite EΞ1, lookup_insert_ne in A by done. exact A. }
    (* facts about the send *)
    assert (∀ o, o ∈ dom Θe → ech o ∈ Cp) as HΘp by (intros o Ho; by apply HΘe).
    destruct Hss as (Ss1 & Ss2 & Ss3).
    assert (∀ o, o ∈ dom Σe → ech o ∈ Cp) as HΣep.
    { intros o Ho. apply Ss2 in Ho as [Ho _]. rewrite <-ech_edual. by apply HΘp. }
    assert (∀ o v, Σv !! o = Some v → Σ !! o = Some v ∧ o ≠ b) as Lv.
    { intros o v Hv. assert ((Σv ∪ Σr) !! o = Some v) as H' by (by apply lookup_union_Some_l).
      rewrite <-Edel in H'. apply lookup_delete_Some in H' as [? ?]. done. }
    assert (∀ o v, Σr !! o = Some v → Σ !! o = Some v ∧ o ≠ b) as Lr.
    { intros o v Hv. assert ((Σv ∪ Σr) !! o = Some v) as H' by (by apply lookup_union_Some_r).
      rewrite <-Edel in H'. apply lookup_delete_Some in H' as [? ?]. done. }
    assert (∀ o v, Σ !! o = Some v → o ≠ b → Σv !! o = Some v ∨ Σr !! o = Some v) as Lvr.
    { intros o v Hv Nob. assert ((Σv ∪ Σr) !! o = Some v) as H' by (rewrite <-Edel; by apply lookup_delete_Some).
      apply lookup_union_Some in H' as [?|?]; auto. }
    assert (∀ o, o ∈ dom Σ → ech o ∉ Cp) as HΣC.
    { intros o Ho Hp. apply (HC1 (ech o) Hp). by apply elem_of_chans_of. }
    assert (∀ o, o ∈ dom Σv → o ∈ dom Σ) as DvΣ by (intros o [v Hv]%elem_of_dom; eapply elem_of_dom_2, Lv; eauto).
    assert (∀ o, o ∈ dom Σr → o ∈ dom Σ) as DrΣ by (intros o [v Hv]%elem_of_dom; eapply elem_of_dom_2, Lr; eauto).
    assert (∀ t, t ∈ dom Σv → t ∉ dom Σr) as Nvr.
    { intros t A B. apply elem_of_dom in A as [? A], B as [? B].
      exact (proj1 (map_disjoint_spec Σv Σr) Dvr t _ _ A B). }
    assert (Σ !! b' = Some (S0', x')) as Lb''.
    { apply lookup_union_Some_raw in Lb' as [A|[_ A]]; [by apply Lr in A as [? _]|].
      exfalso. apply (HΣC b' Hb'). apply HΣep. by eapply elem_of_dom_2. }
    assert (b' ∈ dom Σr) as Hbr.
    { destruct (Lvr b' _ Lb'' (not_eq_sym Nbb)) as [A|A]; [|by eapply elem_of_dom_2].
      exfalso. apply lookup_union_Some_raw in Lb' as [A'|[A0 A']].
      - apply (Nvr b'); by eapply elem_of_dom_2.
      - apply (HΣC b' Hb'). apply HΣep. by eapply elem_of_dom_2. }
    (* the types of the pair *)
    destruct (Hdp (h b) HD) as (T1 & y & T2 & K3 & K4 & Hs3).
    apply (kren_lookup_held h Σ b) in K3; [|apply Hk|done]. rewrite Lb in K3. injection K3 as <- <-.
    rewrite <-Ebb in K4. apply (kren_lookup_held h Σ b') in K4; [|apply Hk|done]. rewrite Lb'' in K4. injection K4 as <- ->.
    destruct (sdual_snd _ _ _ _ _ Hs3 U0) as (U'' & S'' & U1 & Hteq & HdS).
    rewrite U0' in U1. injection U1 as -> <- <-.
    (* the payload *)
    assert (∃ jv, Vm κ cm jv W1 Ψout (payload_at m U x) w) as [jv HVj].
    { destruct AV as [A0 A1]. destruct (decide (c_give κ = 0)) as [Hz0|Hz0]; [exists n; by apply A0|].
      exists ozero. apply A1; [done|done|by right]. }
    assert (dom Σv ∪ dom Θe = dom Ψout) as Hfw by (by rewrite <-dom_mproj, EΨout, dom_union_L).
    assert (Vm κ cm jj W1 Ψout (payload_at m U x) w) as HV0.
    { destruct AV as [A0 A1]. assert (ole (oadd jj (c_give κ)) n) as Lg by (eapply ole_trans; [|exact Hjj]; apply oadd_mono_r; lia).
      destruct (decide (c_give κ = 0)) as [Hz0|Hz0].
      - eapply Vm_down; [|by apply A0]. rewrite Hz0, oadd_0 in Lg. exact Lg.
      - apply A1; [done|exact (oadd_lt _ _ _ Hz0 Lg)|by left]. }
    assert (Vm κ cm jj W1 Ψout (payload_at m U' x‾) w) as HV.
    { rewrite payload_at_dual. rewrite Hcm in HV0 |- *. apply Vm_none_rel. apply Vm_none_rel in HV0.
      apply (proj2 (Vrel_teq κ _ _ _ _ _ _ (teq_payload m U U' x Hteq))). done. }
    set (Θ2 := Σv ∪ Θe). set (Σ1' := <[b' := (S', x‾⁺)]> (<[b := (S, x⁺)]> (Σr ∪ Σe))).
    assert (∀ o, o ∈ dom Θ2 ↔ o ∈ dom Σv ∨ o ∈ dom Θe) as DΘ2 by (intros o; unfold Θ2; by rewrite dom_union_L, elem_of_union).
    assert (∀ o, o ∈ dom Σv → o ∈ dom Σ ∧ o ≠ b ∧ o ≠ b') as Fv.
    { intros o Ho. split_and!; [by apply DvΣ| |].
      - intros ->. apply elem_of_dom in Ho as [v Hv]. by destruct (Lv b v Hv).
      - intros ->. by apply (Nvr b'). }
    assert (∀ o, o ∈ dom Σ → edual o ∉ dom Σ) as Pf by (intros o Ho; by apply Hpf).
    (* the receiver's view *)
    assert (set_map ech (dom Θ2) ## Cp ∖ mchans (dom Ψout)) as Hdj.
    { intros c (o & -> & Ho)%elem_of_map Hc.
      apply elem_of_difference in Hc as [_ Hc]. apply Hc. unfold mchans. rewrite <-Hfw.
      apply elem_of_map. exists o. split; [done|]. apply elem_of_union. by apply DΘ2. }
    assert (∀ o, o ∈ dom Θe → o ∉ dom Σ) as ΘΣ by (intros o Ho Ho'; by apply (HΣC o Ho'), HΘp).
    assert (∀ o, o ∈ dom Σe → o ∉ dom Σ) as EΣ by (intros o Ho Ho'; by apply (HΣC o Ho'), HΣep).
    assert (∀ o, o ∈ dom Σ1' ↔ o = b' ∨ o = b ∨ o ∈ dom Σr ∨ o ∈ dom Σe) as DΣ1'.
    { intros o. unfold Σ1'. rewrite !dom_insert_L, dom_union_L, !elem_of_union, !elem_of_singleton. tauto. }
    assert (ifc_matches Σ1' Θ2) as Hok2.
    { split.
      - intros o Ho Ho'. apply DΣ1' in Ho'. apply DΘ2 in Ho as [Ho|Ho].
        + destruct (Fv o Ho) as (Ho1 & N1 & N2). destruct Ho' as [?|[?|[Ho'|Ho']]]; [done|done| |].
          * by apply (Nvr o).
          * by apply (EΣ o Ho').
        + destruct Ho' as [->|[->|[Ho'|Ho']]].
          * by apply (ΘΣ b').
          * by apply (ΘΣ b).
          * apply (ΘΣ o Ho). by apply DrΣ.
          * apply Ss2 in Ho' as [_ Ho']. done.
      - intros o S1 y1 S1' y1' Q1 Q2. unfold Θ2 in Q1. apply lookup_union_Some_raw in Q1 as [Q1|[Q10 Q1]].
        + exfalso. assert (o ∈ dom Σv) as Ho by (by eapply elem_of_dom_2). destruct (Fv o Ho) as (Ho' & _ & _).
          assert (edual o ∈ dom (Σ1' ∪ Θ2)) as Hee by (by eapply elem_of_dom_2).
          rewrite dom_union_L, elem_of_union, DΣ1', DΘ2 in Hee.
          destruct Hee as [[E|[E|[E|E]]]|[E|E]].
          * apply (Pf o Ho'). by rewrite E.
          * apply (Pf o Ho'). by rewrite E.
          * apply (Pf o Ho'). by apply DrΣ.
          * apply (HΣC o Ho'). rewrite <-ech_edual. by apply HΣep.
          * apply (Pf o Ho'). by apply DvΣ.
          * apply (HΣC o Ho'). rewrite <-ech_edual. by apply HΘp.
        + assert (o ∈ dom Θe) as Ho by (by eapply elem_of_dom_2).
          assert (edual o ∉ dom Σ) as No by (intros A; apply (HΣC _ A); rewrite ech_edual; by apply HΘp).
          destruct (Ss3 o S1 y1 Q1) as (S1'' & B & HsB).
          assert (Σ1' !! edual o = Σe !! edual o) as E1.
          { unfold Σ1'. rewrite !lookup_insert_ne by (intros E; apply No; rewrite <-E; done).
            rewrite lookup_union. destruct (Σr !! edual o) eqn:Er; [|by destruct (Σe !! edual o)].
            exfalso. apply No. apply (DrΣ (edual o)). by eapply elem_of_dom_2. }
          assert (Θ2 !! edual o = Θe !! edual o) as E2.
          { unfold Θ2. rewrite lookup_union. destruct (Σv !! edual o) eqn:Ev; [|by destruct (Θe !! edual o)].
            exfalso. apply No. apply (DvΣ (edual o)). by eapply elem_of_dom_2. }
          rewrite lookup_union, E1, E2, <-lookup_union in Q2. rewrite Q2 in B. injection B as <- <-. done. }
    assert (dom Ψout = dom Θ2) as DΨo by (unfold Θ2; by rewrite <-dom_mproj, EΨout).
    (* the environment after the receive *)
    set (Σ2 := <[b' := (S', x‾⁺)]> (<[b := (S, x⁺)]> Σ)).
    assert (recv_env Σ1' Θ2 = Σ2) as Erv.
    { apply map_eq. intros o. apply option_eq. intros v. rewrite (recv_env_lookup' _ _ _ _ Hok2). unfold Σ2.
      rewrite !lookup_insert_Some. split.
      - intros [[A N]|[A N]].
        + unfold Σ1' in A. rewrite !lookup_insert_Some in A.
          destruct A as [[-> <-]|[Nb1 [[-> <-]|[Nb2 A]]]]; [by left|right; split; [done|by left]|].
          right. split; [done|]. right. split; [done|].
          apply lookup_union_Some_raw in A as [A|[_ A]]; [by apply Lr in A as [? _]|].
          exfalso. apply N. apply DΘ2. right. apply Ss2. by eapply elem_of_dom_2.
        + destruct N as [N1 N2]. unfold Θ2 in A. apply lookup_union_Some_raw in A as [A|[A0 A]].
          * destruct (Fv o (elem_of_dom_2 _ _ _ A)) as (_ & Nb1 & Nb2). right. split; [done|]. right.
            split; [done|]. by apply Lv in A as [? _].
          * exfalso. destruct v as [vS vy]. destruct (Ss3 o _ _ A) as (S1'' & B & _). apply lookup_union_Some_raw in B as [B|[_ B]].
            -- apply N1. apply DΣ1'. right. right. right. by eapply elem_of_dom_2.
            -- apply N2. apply DΘ2. right. by eapply elem_of_dom_2.
      - assert (edual b' ∉ dom Θ2 ∧ edual b ∉ dom Θ2) as [Nb1' Nb2'].
        { split; intros A; apply DΘ2 in A as [A|A].
          - apply (Pf b' Hb'). by apply DvΣ.
          - apply (HΣC b' Hb'). rewrite <-ech_edual. by apply HΘp.
          - apply (Pf b Hb). by apply DvΣ.
          - apply (HΣC b Hb). rewrite <-ech_edual. by apply HΘp. }
        intros [[-> <-]|[Nb1 [[-> <-]|[Nb2 A]]]].
        + left. split; [unfold Σ1'; apply lookup_insert_eq|done].
        + left. split; [unfold Σ1'; rewrite lookup_insert_ne by done; apply lookup_insert_eq|done].
        + destruct (Lvr o v A (not_eq_sym Nb2)) as [Av|Ar].
          * right. split; [by apply lookup_union_Some_l|]. split.
            -- rewrite DΣ1'. intros [E|[E|[E|E]]].
               ++ apply (Pf b' Hb'). rewrite <-E, edual_edual. by apply DvΣ; eapply elem_of_dom_2.
               ++ apply (Pf b Hb). rewrite <-E, edual_edual. by apply DvΣ; eapply elem_of_dom_2.
               ++ apply (Pf o); [by apply DvΣ; eapply elem_of_dom_2|by apply DrΣ].
               ++ apply (HΣC o); [by apply DvΣ; eapply elem_of_dom_2|rewrite <-ech_edual; by apply HΣep].
            -- intros E. apply DΘ2 in E as [E|E].
               ++ apply (Pf o); [by apply DvΣ; eapply elem_of_dom_2|by apply DvΣ].
               ++ apply (HΣC o); [by apply DvΣ; eapply elem_of_dom_2|rewrite <-ech_edual; by apply HΘp].
          * left. split.
            -- unfold Σ1'. rewrite !lookup_insert_ne by done. by apply lookup_union_Some_l.
            -- intros E. apply DΘ2 in E as [E|E].
               ++ apply (Pf o); [by apply DrΣ; eapply elem_of_dom_2|by apply DvΣ].
               ++ apply (HΣC o); [by apply DrΣ; eapply elem_of_dom_2|rewrite <-ech_edual; by apply HΘp]. }
    assert ((Cp ∖ mchans (dom Ψout)) ∖ ∅ ∪ ifc_closed Σ1' Θ2 = Cp) as Erb.
    { rewrite ?difference_empty_L. apply set_eq. intros c. rewrite elem_of_union, elem_of_difference, closed_elem'. split.
      - intros [[? _]|(o & Ho & <- & Eo)]; [done|]. apply DΘ2 in Ho as [Ho|Ho].
        + exfalso. destruct (Fv o Ho) as (Ho' & _ & _).
          destruct Eo as [Eo|Eo]; [rewrite DΣ1' in Eo; destruct Eo as [E|[E|[E|E]]]|apply DΘ2 in Eo as [E|E]].
          * apply (Pf b' Hb'). by rewrite <-E, edual_edual.
          * apply (Pf b Hb). by rewrite <-E, edual_edual.
          * apply (Pf o Ho'). by apply DrΣ.
          * apply (HΣC o Ho'). rewrite <-ech_edual. by apply HΣep.
          * apply (Pf o Ho'). by apply DvΣ.
          * apply (HΣC o Ho'). rewrite <-ech_edual. by apply HΘp.
        + by apply HΘp.
      - intros Hc. destruct (decide (c ∈ mchans (dom Ψout))) as [Hw|Hw]; [right|by left].
        unfold mchans in Hw. rewrite <-Hfw in Hw. apply elem_of_map in Hw as (o & -> & Ho). apply elem_of_union in Ho as [Ho|Ho].
        + exfalso. apply (HΣC o); [by apply DvΣ|done].
        + exists o. split; [by apply DΘ2; right|]. split; [done|]. destruct (decide (edual o ∈ dom Θe)) as [E|E]; [by right; apply DΘ2; right|].
          left. apply DΣ1'. right. right. right. apply Ss2. rewrite edual_edual. done. }
    assert (<[b' := (S', x‾⁺)]> (mproj (hifc (Cp ∖ mchans (dom Ψout)) Ξ1)) = Σ1') as Eenv by (by rewrite EΞ1).
    assert (Cp ## chans_of Σ2) as HCΣ2.
    { intros c Hc Hc'. apply chans_of_elem in Hc' as (o & Ho & <-). unfold Σ2 in Ho. rewrite !dom_insert_L in Ho.
      apply (HΣC o); [|done]. apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_singleton in Ho as ->; done|].
      apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_singleton in Ho as ->; done|done]. }
    assert (Pm κ cm jj W1 (hlift Σ2) T (Cp, <[j := g1]> (<[i := e1]> M))) as P2.
    { epose proof (AR jj Ψout (hlift Σ2) _ L4) as P2. simpl in P2. rewrite Eenv, EΨout in P2. fold Θ2 in P2.
      rewrite Erb in P2. apply P2.
      - rewrite DΨo. pose proof Hdj as X. set_solver.
      - split; [reflexivity|exact Hok2].
      - rewrite mproj_hifc_hlift by done. by rewrite Erv.
      - by rewrite Hcm.
      - done. }
    destruct (pair_update b b' S S' (x⁺) (soup (<[j := g1]> (<[i := e1]> M)))
      (<[j := g1]> (<[i := e1]> M)) (<[j := g1']> (<[i := e1']> M'))) as (F & G & EΣq); try done.
    - apply mrel_insert; [apply mrel_insert; [apply Hr|done]|done].
    - apply (HL jj L5 W1 (hlift Σ2) T (Cp, <[j := g1]> (<[i := e1]> M)) _ h D (hlift Σq) P2).
      + simpl. rewrite mproj_hifc_hlift by done. unfold Σ2. rewrite pt_dual_shift. exact F.
      + simpl. rewrite mproj_hifc_hlift by done. unfold Σ2. rewrite pt_dual_shift. exact G.
      + apply hfz_of. intros N HN. by rewrite Hcm in HN.
      + rewrite Hcm. simpl. rewrite mproj_hifc_hlift by apply HCq.
        rewrite hifc_hforget by apply HDq.
        rewrite (mproj_hifc_fused h D (Cp, <[j := g1]> (<[i := e1]> M)) (hlift Σ2) Cq);
          [|simpl; rewrite mproj_hifc_hlift by done; unfold Σ2; rewrite pt_dual_shift; by destruct G|simpl; by destruct G as (_ & ? & _)].
        simpl. rewrite mproj_hifc_hlift by done. unfold Σ2. rewrite pt_dual_shift. rewrite EΣq. apply senv_eqv_refl.
  Qed.
  (** A synchronization of p acts on a restricted channel at mode [Some N]:
      both ends are held, and Σ has no dual pair. *)
  Local Lemma sync_restr b : b ∈ dom Ξ → edual b ∈ dom Ξ → ech b ∈ Cp.
  Proof.
    intros H1 H2. destruct (decide (ech b ∈ Cp)) as [|Nb]; [done|]. exfalso.
    apply (Hpf b); rewrite dom_mproj; apply dom_hifc; [done|]. by rewrite ech_edual.
  Qed.

  Local Lemma self_msg_some NN i j b b' w w' e e1 e1' g g1 g1' : cm = Some NN →
    i ≠ j → M !! i = Some e → M !! j = Some g →
    tstep e (LSess (SSend b w)) e1 → tstep g (LSess (SRecv b' w)) g1 → crel R w w' →
    crel R e1 e1' → crel R g1 g1' → b ∈ dom Σ → b' ∈ dom Σ → ech (h b) ∈ D → h b' = edual (h b) →
    ∃ Ξq', hnext Cq (EvSync i j (SSend (h b) w')) Ξq Ξq' ∧
      ∀ jj, ole (oadd jj (c_give κ + c_take κ)) n →
        Pm κ cm jj W1 Ξq' T (Cq, <[j := g1']> (<[i := e1']> M')).
  Proof.
    intros HN Hij He Hg Hs1 Hs2 Rw Hc1 Hc2 Hb Hb' HD Ebb.
    pose proof (HokN NN HN) as Hk0.
    assert (ech b ∉ Cp) as Nb by (intros Hp; by apply (notD b Hp)).
    assert (ech b' ∉ Cp) as Nb' by (intros Hp; apply (notD b' Hp); by rewrite Ebb, ech_edual).
    assert (b ≠ b') as Nbb by (intros <-; apply (edual_ne (h b)); by rewrite <-Ebb).
    destruct (proj2 Hs) as [HT Hpf].
    pose proof HC as (_ & _ & _ & _ & H2 & H3 & _).
    assert (istep (Cp, M) (EvOffer i (SSend b w)) (Cp ∖ fchans w, <[i := e1]> M)) as St1.
    { eapply p_act_session; [done|done|]. simpl. intros c A B. apply elem_of_singleton in A as ->. done. }
    destruct (H2 _ _ _ _ St1)
      as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ1 & LbΨ & U0 & DvrΨ & EdelΨ & HΘe & Hss & EΨout & EΞ1 & Hcnt & AV & AP).
    change ((Cp, M).1) with Cp in *.
    pose proof (send_exact_hifc _ _ _ _ _ _ _ EdelΨ EΨout HΘe) as HΘx.
    rewrite (sscope_set _ _ _ _ HΘx) in EΞ1, AP. simpl in EΞ1.
    set (Σv := mproj Ψv) in *. set (Σr := mproj Ψr) in *.
    assert (Σ !! b = Some (S0, x)) as Lb by (apply lookup_mproj_Some; eauto).
    assert (Σv ##ₘ Σr) as Dvr by (by apply mdisj).
    assert (delete b Σ = Σv ∪ Σr) as Edel by (by rewrite <-mproj_delete, EdelΨ, mproj_union).
    assert (istep (Cp ∖ mchans (dom Ψout), <[i := e1]> M) (EvOffer j (SRecv b' w)) ((Cp ∖ mchans (dom Ψout)) ∖ ∅, <[j := g1]> (<[i := e1]> M))) as St2.
    { eapply p_act_session; [by rewrite lookup_insert_ne|done|]. simpl.
      intros c A B. apply elem_of_singleton in A as ->. apply elem_of_difference in B as [? _]. done. }
    assert (istep (Cp, M) (EvOffer j (SRecv b' w)) (Cp ∖ ∅, <[j := g1]> M)) as St1j.
    { eapply p_act_session; [done|done|]. simpl. intros c A B. apply elem_of_singleton in A as ->. done. }
    destruct (H3 _ _ _ _ St1j) as (S0' & x' & fm' & m' & U' & S' & LbΨ' & U0' & ARX & _).
    destruct fm' as [aj mj].
    rewrite HN in Hcnt, ARX. cbn [cnt] in Hcnt, ARX. destruct Hcnt as (Hso & Hnx & Hdu & _ & Hun & Hupr).
    apply hide_in in Hun. apply hide_in in Hupr. destruct ARX as [Ξw HLw].
    destruct Hnx as (S0i & xi & ai & ti & ξi & Ui & Si & Ξa & Ξa2 & Ebi & Ubi & Hwi & HLa & Hra & EΞ1a).
    assert (S0i = S0 ∧ xi = x) as [-> ->].
    { apply lookup_hifc_Some in LbΨ as [_ [t L]]. rewrite Ebi in L. by injection L as -> -> -> _. }
    rewrite U0 in Ubi. injection Ubi as <- <- <-.
    assert (Ξ !! b' = Some (j, ((S0', x'), (aj, mj)))) as Ebj.
    { apply lookup_hifc_Some in LbΨ' as [_ [t L]].
      assert (waits (Cp, M) j b') as Wj.
      { exists g, (SRecv b' w), g1. simpl. split_and!; [done|done|]. apply elem_of_singleton. done. }
      destruct (hk_redex Hk0 j b' Wj) as [en L']; [left; by eapply elem_of_dom_2|]. rewrite L in L'. injection L' as Et _. by subst t. }
    assert (b' ∉ dom Ψout) as Nbw.
    { intros Hbw. destruct (Hwi b' Hbw) as [[en L]|[Hn0 _]]; [rewrite Ebj in L; injection L as Eij _; by apply Hij|].
      apply Hn0. by eapply elem_of_dom_2. }
    assert (Ξa !! b' = Some (j, ((S0', x'), (aj, mj)))) as Eaj.
    { destruct HLa as (_ & Hk' & _). apply (Hk' b' _ Ebj). left. simpl. by apply not_eq_sym. }
    assert (Ξa2 !! b' = Some (j, ((S0', x'), (aj, mj)))) as Ea2j by (rewrite (hopen_out _ _ _ _ b' Hra Nb'); exact Eaj).
    assert (Ξ1 !! b' = Some (j, ((S0', x'), (aj, mj)))) as E1j.
    { rewrite EΞ1a, lookup_insert_ne by done. apply map_lookup_filter_Some. by split. }
    assert ((Σr ∪ Σe) !! b' = Some (S0', x')) as Lb'.
    { assert (mproj (hifc (Cp ∖ mchans (dom Ψout)) Ξ1) !! b' = Some (S0', x')) as A.
      { apply lookup_mproj_Some. exists (aj, mj). apply lookup_hifc_Some.
        split; [intros [? _]%elem_of_difference; done|eauto]. }
      rewrite EΞ1, lookup_insert_ne in A by done. exact A. }
    (* facts about the send *)
    assert (∀ o, o ∈ dom Θe → ech o ∈ Cp) as HΘp by (intros o Ho; by apply HΘe).
    destruct Hss as (Ss1 & Ss2 & Ss3).
    assert (∀ o, o ∈ dom Σe → ech o ∈ Cp) as HΣep.
    { intros o Ho. apply Ss2 in Ho as [Ho _]. rewrite <-ech_edual. by apply HΘp. }
    assert (∀ o v, Σv !! o = Some v → Σ !! o = Some v ∧ o ≠ b) as Lv.
    { intros o v Hv. assert ((Σv ∪ Σr) !! o = Some v) as H' by (by apply lookup_union_Some_l).
      rewrite <-Edel in H'. apply lookup_delete_Some in H' as [? ?]. done. }
    assert (∀ o v, Σr !! o = Some v → Σ !! o = Some v ∧ o ≠ b) as Lr.
    { intros o v Hv. assert ((Σv ∪ Σr) !! o = Some v) as H' by (by apply lookup_union_Some_r).
      rewrite <-Edel in H'. apply lookup_delete_Some in H' as [? ?]. done. }
    assert (∀ o v, Σ !! o = Some v → o ≠ b → Σv !! o = Some v ∨ Σr !! o = Some v) as Lvr.
    { intros o v Hv Nob. assert ((Σv ∪ Σr) !! o = Some v) as H' by (rewrite <-Edel; by apply lookup_delete_Some).
      apply lookup_union_Some in H' as [?|?]; auto. }
    assert (∀ o, o ∈ dom Σ → ech o ∉ Cp) as HΣC.
    { intros o Ho Hp. apply (HC1 (ech o) Hp). by apply elem_of_chans_of. }
    assert (∀ o, o ∈ dom Σv → o ∈ dom Σ) as DvΣ by (intros o [v Hv]%elem_of_dom; eapply elem_of_dom_2, Lv; eauto).
    assert (∀ o, o ∈ dom Σr → o ∈ dom Σ) as DrΣ by (intros o [v Hv]%elem_of_dom; eapply elem_of_dom_2, Lr; eauto).
    assert (∀ t, t ∈ dom Σv → t ∉ dom Σr) as Nvr.
    { intros t A B. apply elem_of_dom in A as [? A], B as [? B].
      exact (proj1 (map_disjoint_spec Σv Σr) Dvr t _ _ A B). }
    assert (Σ !! b' = Some (S0', x')) as Lb''.
    { apply lookup_union_Some_raw in Lb' as [A|[_ A]]; [by apply Lr in A as [? _]|].
      exfalso. apply (HΣC b' Hb'). apply HΣep. by eapply elem_of_dom_2. }
    assert (b' ∈ dom Σr) as Hbr.
    { destruct (Lvr b' _ Lb'' (not_eq_sym Nbb)) as [A|A]; [|by eapply elem_of_dom_2].
      exfalso. apply lookup_union_Some_raw in Lb' as [A'|[A0 A']].
      - apply (Nvr b'); by eapply elem_of_dom_2.
      - apply (HΣC b' Hb'). apply HΣep. by eapply elem_of_dom_2. }
    (* the types of the pair *)
    destruct (Hdp (h b) HD) as (T1 & y & T2 & K3 & K4 & Hs3).
    apply (kren_lookup_held h Σ b) in K3; [|apply Hk|done]. rewrite Lb in K3. injection K3 as <- <-.
    rewrite <-Ebb in K4. apply (kren_lookup_held h Σ b') in K4; [|apply Hk|done]. rewrite Lb'' in K4. injection K4 as <- ->.
    destruct (sdual_snd _ _ _ _ _ Hs3 U0) as (U'' & S'' & U1 & Hteq & HdS).
    rewrite U0' in U1. injection U1 as -> <- <-.
    (* the payload *)
    assert (∃ jv, Vm κ cm jv W1 Ψout (payload_at m U x) w) as [jv HVj].
    { destruct AV as [A0 A1]. destruct (decide (c_give κ = 0)) as [Hz0|Hz0]; [exists n; by apply A0|].
      exists ozero. apply A1; [done|done|by right]. }
    assert (dom Σv ∪ dom Θe = dom Ψout) as Hfw by (by rewrite <-dom_mproj, EΨout, dom_union_L).
    set (Θ2 := Σv ∪ Θe). set (Σ1' := <[b' := (S', x‾⁺)]> (<[b := (S, x⁺)]> (Σr ∪ Σe))).
    assert (∀ o, o ∈ dom Θ2 ↔ o ∈ dom Σv ∨ o ∈ dom Θe) as DΘ2 by (intros o; unfold Θ2; by rewrite dom_union_L, elem_of_union).
    assert (∀ o, o ∈ dom Σv → o ∈ dom Σ ∧ o ≠ b ∧ o ≠ b') as Fv.
    { intros o Ho. split_and!; [by apply DvΣ| |].
      - intros ->. apply elem_of_dom in Ho as [v Hv]. by destruct (Lv b v Hv).
      - intros ->. by apply (Nvr b'). }
    assert (∀ o, o ∈ dom Σ → edual o ∉ dom Σ) as Pf by (intros o Ho; by apply Hpf).
    (* the receiver's view *)
    assert (set_map ech (dom Θ2) ## Cp ∖ mchans (dom Ψout)) as Hdj.
    { intros c (o & -> & Ho)%elem_of_map Hc.
      apply elem_of_difference in Hc as [_ Hc]. apply Hc. unfold mchans. rewrite <-Hfw.
      apply elem_of_map. exists o. split; [done|]. apply elem_of_union. by apply DΘ2. }
    assert (∀ o, o ∈ dom Θe → o ∉ dom Σ) as ΘΣ by (intros o Ho Ho'; by apply (HΣC o Ho'), HΘp).
    assert (∀ o, o ∈ dom Σe → o ∉ dom Σ) as EΣ by (intros o Ho Ho'; by apply (HΣC o Ho'), HΣep).
    assert (∀ o, o ∈ dom Σ1' ↔ o = b' ∨ o = b ∨ o ∈ dom Σr ∨ o ∈ dom Σe) as DΣ1'.
    { intros o. unfold Σ1'. rewrite !dom_insert_L, dom_union_L, !elem_of_union, !elem_of_singleton. tauto. }
    assert (ifc_matches Σ1' Θ2) as Hok2.
    { split.
      - intros o Ho Ho'. apply DΣ1' in Ho'. apply DΘ2 in Ho as [Ho|Ho].
        + destruct (Fv o Ho) as (Ho1 & N1 & N2). destruct Ho' as [?|[?|[Ho'|Ho']]]; [done|done| |].
          * by apply (Nvr o).
          * by apply (EΣ o Ho').
        + destruct Ho' as [->|[->|[Ho'|Ho']]].
          * by apply (ΘΣ b').
          * by apply (ΘΣ b).
          * apply (ΘΣ o Ho). by apply DrΣ.
          * apply Ss2 in Ho' as [_ Ho']. done.
      - intros o S1 y1 S1' y1' Q1 Q2. unfold Θ2 in Q1. apply lookup_union_Some_raw in Q1 as [Q1|[Q10 Q1]].
        + exfalso. assert (o ∈ dom Σv) as Ho by (by eapply elem_of_dom_2). destruct (Fv o Ho) as (Ho' & _ & _).
          assert (edual o ∈ dom (Σ1' ∪ Θ2)) as Hee by (by eapply elem_of_dom_2).
          rewrite dom_union_L, elem_of_union, DΣ1', DΘ2 in Hee.
          destruct Hee as [[E|[E|[E|E]]]|[E|E]].
          * apply (Pf o Ho'). by rewrite E.
          * apply (Pf o Ho'). by rewrite E.
          * apply (Pf o Ho'). by apply DrΣ.
          * apply (HΣC o Ho'). rewrite <-ech_edual. by apply HΣep.
          * apply (Pf o Ho'). by apply DvΣ.
          * apply (HΣC o Ho'). rewrite <-ech_edual. by apply HΘp.
        + assert (o ∈ dom Θe) as Ho by (by eapply elem_of_dom_2).
          assert (edual o ∉ dom Σ) as No by (intros A; apply (HΣC _ A); rewrite ech_edual; by apply HΘp).
          destruct (Ss3 o S1 y1 Q1) as (S1'' & B & HsB).
          assert (Σ1' !! edual o = Σe !! edual o) as E1.
          { unfold Σ1'. rewrite !lookup_insert_ne by (intros E; apply No; rewrite <-E; done).
            rewrite lookup_union. destruct (Σr !! edual o) eqn:Er; [|by destruct (Σe !! edual o)].
            exfalso. apply No. apply (DrΣ (edual o)). by eapply elem_of_dom_2. }
          assert (Θ2 !! edual o = Θe !! edual o) as E2.
          { unfold Θ2. rewrite lookup_union. destruct (Σv !! edual o) eqn:Ev; [|by destruct (Θe !! edual o)].
            exfalso. apply No. apply (DvΣ (edual o)). by eapply elem_of_dom_2. }
          rewrite lookup_union, E1, E2, <-lookup_union in Q2. rewrite Q2 in B. injection B as <- <-. done. }
    assert (dom Ψout = dom Θ2) as DΨo by (unfold Θ2; by rewrite <-dom_mproj, EΨout).
    (* the environment after the receive *)
    set (Σ2 := <[b' := (S', x‾⁺)]> (<[b := (S, x⁺)]> Σ)).
    assert (recv_env Σ1' Θ2 = Σ2) as Erv.
    { apply map_eq. intros o. apply option_eq. intros v. rewrite (recv_env_lookup' _ _ _ _ Hok2). unfold Σ2.
      rewrite !lookup_insert_Some. split.
      - intros [[A N]|[A N]].
        + unfold Σ1' in A. rewrite !lookup_insert_Some in A.
          destruct A as [[-> <-]|[Nb1 [[-> <-]|[Nb2 A]]]]; [by left|right; split; [done|by left]|].
          right. split; [done|]. right. split; [done|].
          apply lookup_union_Some_raw in A as [A|[_ A]]; [by apply Lr in A as [? _]|].
          exfalso. apply N. apply DΘ2. right. apply Ss2. by eapply elem_of_dom_2.
        + destruct N as [N1 N2]. unfold Θ2 in A. apply lookup_union_Some_raw in A as [A|[A0 A]].
          * destruct (Fv o (elem_of_dom_2 _ _ _ A)) as (_ & Nb1 & Nb2). right. split; [done|]. right.
            split; [done|]. by apply Lv in A as [? _].
          * exfalso. destruct v as [vS vy]. destruct (Ss3 o _ _ A) as (S1'' & B & _). apply lookup_union_Some_raw in B as [B|[_ B]].
            -- apply N1. apply DΣ1'. right. right. right. by eapply elem_of_dom_2.
            -- apply N2. apply DΘ2. right. by eapply elem_of_dom_2.
      - assert (edual b' ∉ dom Θ2 ∧ edual b ∉ dom Θ2) as [Nb1' Nb2'].
        { split; intros A; apply DΘ2 in A as [A|A].
          - apply (Pf b' Hb'). by apply DvΣ.
          - apply (HΣC b' Hb'). rewrite <-ech_edual. by apply HΘp.
          - apply (Pf b Hb). by apply DvΣ.
          - apply (HΣC b Hb). rewrite <-ech_edual. by apply HΘp. }
        intros [[-> <-]|[Nb1 [[-> <-]|[Nb2 A]]]].
        + left. split; [unfold Σ1'; apply lookup_insert_eq|done].
        + left. split; [unfold Σ1'; rewrite lookup_insert_ne by done; apply lookup_insert_eq|done].
        + destruct (Lvr o v A (not_eq_sym Nb2)) as [Av|Ar].
          * right. split; [by apply lookup_union_Some_l|]. split.
            -- rewrite DΣ1'. intros [E|[E|[E|E]]].
               ++ apply (Pf b' Hb'). rewrite <-E, edual_edual. by apply DvΣ; eapply elem_of_dom_2.
               ++ apply (Pf b Hb). rewrite <-E, edual_edual. by apply DvΣ; eapply elem_of_dom_2.
               ++ apply (Pf o); [by apply DvΣ; eapply elem_of_dom_2|by apply DrΣ].
               ++ apply (HΣC o); [by apply DvΣ; eapply elem_of_dom_2|rewrite <-ech_edual; by apply HΣep].
            -- intros E. apply DΘ2 in E as [E|E].
               ++ apply (Pf o); [by apply DvΣ; eapply elem_of_dom_2|by apply DvΣ].
               ++ apply (HΣC o); [by apply DvΣ; eapply elem_of_dom_2|rewrite <-ech_edual; by apply HΘp].
          * left. split.
            -- unfold Σ1'. rewrite !lookup_insert_ne by done. by apply lookup_union_Some_l.
            -- intros E. apply DΘ2 in E as [E|E].
               ++ apply (Pf o); [by apply DrΣ; eapply elem_of_dom_2|by apply DvΣ].
               ++ apply (HΣC o); [by apply DrΣ; eapply elem_of_dom_2|rewrite <-ech_edual; by apply HΘp]. }
    assert ((Cp ∖ mchans (dom Ψout)) ∖ ∅ ∪ ifc_closed Σ1' Θ2 = Cp) as Erb.
    { rewrite ?difference_empty_L. apply set_eq. intros c. rewrite elem_of_union, elem_of_difference, closed_elem'. split.
      - intros [[? _]|(o & Ho & <- & Eo)]; [done|]. apply DΘ2 in Ho as [Ho|Ho].
        + exfalso. destruct (Fv o Ho) as (Ho' & _ & _).
          destruct Eo as [Eo|Eo]; [rewrite DΣ1' in Eo; destruct Eo as [E|[E|[E|E]]]|apply DΘ2 in Eo as [E|E]].
          * apply (Pf b' Hb'). by rewrite <-E, edual_edual.
          * apply (Pf b Hb). by rewrite <-E, edual_edual.
          * apply (Pf o Ho'). by apply DrΣ.
          * apply (HΣC o Ho'). rewrite <-ech_edual. by apply HΣep.
          * apply (Pf o Ho'). by apply DvΣ.
          * apply (HΣC o Ho'). rewrite <-ech_edual. by apply HΘp.
        + by apply HΘp.
      - intros Hc. destruct (decide (c ∈ mchans (dom Ψout))) as [Hw|Hw]; [right|by left].
        unfold mchans in Hw. rewrite <-Hfw in Hw. apply elem_of_map in Hw as (o & -> & Ho). apply elem_of_union in Ho as [Ho|Ho].
        + exfalso. apply (HΣC o); [by apply DvΣ|done].
        + exists o. split; [by apply DΘ2; right|]. split; [done|]. destruct (decide (edual o ∈ dom Θe)) as [E|E]; [by right; apply DΘ2; right|].
          left. apply DΣ1'. right. right. right. apply Ss2. rewrite edual_edual. done. }
    assert (<[b' := (S', x‾⁺)]> (mproj (hifc (Cp ∖ mchans (dom Ψout)) Ξ1)) = Σ1') as Eenv by (by rewrite EΞ1).
    assert (Cp ## chans_of Σ2) as HCΣ2.
    { intros c Hc Hc'. apply chans_of_elem in Hc' as (o & Ho & <-). unfold Σ2 in Ho. rewrite !dom_insert_L in Ho.
      apply (HΣC o); [|done]. apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_singleton in Ho as ->; done|].
      apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_singleton in Ho as ->; done|done]. }
    (* the held ends after the synchronization *)
    assert (hpay j {[b']} Ξa) as Hpa.
    { apply (hpay_hlow_other i j {[b']} ({[b]} ∪ dom Ψout) Ξ Ξa); [done|exact (hpay_of_hlow _ _ _ _ HLw)|exact HLa]. }
    set (Ξb := hlmax j {[b']} Ξa).
    assert (hlow j {[b']} Ξa Ξb) as HLb by (by apply hlmax_hlow).
    set (Ξc := map_imap (λ o he, Some (if decide (o ∈ dom Ψout) then (j, (he.2.1, (default he.2 (Ψout !! o)).2)) else he)) Ξb).
    assert (∀ o, Ξc !! o = (λ he, if decide (o ∈ dom Ψout) then (j, (he.2.1, (default he.2 (Ψout !! o)).2)) else he) <$> Ξb !! o) as LC.
    { intros o. unfold Ξc. rewrite map_lookup_imap. by destruct (Ξb !! o). }
    assert (∀ e0, e0 ∈ dom Ψout → e0 ∈ dom Ξ → holds Ξb i e0) as Hwb.
    { intros e0 He0 Hd0. apply (hlow_holds _ _ _ _ _ _ HLb), (hlow_holds _ _ _ _ _ _ HLa).
      by apply (holds_payload_dom _ _ e0 Cp (Hwi e0 He0)). }
    assert (∀ o en, o ∈ dom Ψout → Ξb !! o = Some (i, en) → Ξ !! o = Some (i, en)) as Hbw.
    { intros o en Ho E. pose proof (hlow_other j i {[b']} Ξa Ξb o en (not_eq_sym Hij) HLb E) as Ea.
      assert (o ∈ dom Ξ) as [he L]%elem_of_dom by (rewrite <-(hlow_dom _ _ _ _ HLa); by eapply elem_of_dom_2).
      destruct HLa as (_ & Hk' & _). rewrite (Hk' o he L (or_intror (elem_of_union_r _ _ _ Ho))) in Ea. by rewrite L. }
    assert (hmove i j (dom Ψout) Ξb Ξc) as HM.
    { split_and!.
      - unfold Ξc. by rewrite dom_imap_some.
      - intros o he E Ho. rewrite LC, E. simpl. by rewrite decide_False.
      - intros o en Ho E. destruct (Hso o en (Hbw o en Ho E) Ho) as (S1 & a' & Eo & _ & Ha'). exists a'. split; [|done].
        rewrite LC, E. simpl. rewrite decide_True by done. by rewrite Eo. }
    assert (dom Ξc = dom Ξ) as DΞc.
    { unfold Ξc, Ξb, hlmax. rewrite !dom_imap_some. by rewrite (hlow_dom _ _ _ _ HLa). }
    (* facts about the entries *)
    assert (∀ k, k ∈ dom Ξ → edual k ∈ dom Ξ → ech k ∈ Cp) as Hrs.
    { intros k Hk1 Hk2. destruct (decide (ech k ∈ Cp)) as [|Nk]; [done|]. exfalso.
      apply (Hpf k); rewrite dom_mproj; apply dom_hifc; (split; [rewrite ?ech_edual; done|done]). }
    assert (∀ k, ech k ∈ Cp → k ≠ b ∧ k ≠ b') as HnbC.
    { intros k Hc. split; intros ->; done. }
    assert (∀ k ha, Ξa !! k = Some ha → ech k ∈ Cp → ha.2.1.1 = sres) as Hsa.
    { intros k [t [[Sa ya] fa]] Ea Hc. pose proof (f_equal (λ mm, mm !! k) (hfst_hlow _ _ _ _ HLa)) as Ef. simpl in Ef.
      rewrite !lookup_hfst, Ea in Ef. destruct (Ξ !! k) as [[t0 [[S1 y1] f1]]|] eqn:E0; [|done]. simpl in Ef. injection Ef as <- <-.
      exact (hk_shape Hk0 k t0 Sa ya f1 Hc E0). }
    assert (∀ A B, ssub (dual A) B → (idle A ↔ idle B)) as Hid.
    { intros A B Hs'. rewrite <-(idle_ssub _ _ Hs'). symmetry. apply idle_dual_f. }
    assert (∀ k, k ∈ dom Ψout → ech k ∈ mchans (dom Ψout)) as Hfch.
    { intros k Hk'. apply elem_of_mchans. by exists k. }
    assert (∀ k, ech k ∈ mchans (dom Ψout) → k ∉ dom Ψout → edual k ∈ dom Ψout) as Hfdu.
    { intros k Hk' Nk. apply elem_of_mchans in Hk' as (e0 & He0 & Ee). apply ech_eq in Ee as [->| ->]; [done|]. by rewrite edual_edual. }
    assert (∀ k, k ∉ dom Ψout → ech k ∈ Cp → ech k ∈ mchans (dom Ψout) → hfst Ξa2 !! k = Σe !! k) as HΣe.
    { intros k Nk Hc Hf0. pose proof (f_equal (λ mm, mm !! k) EΞ1) as Ek. simpl in Ek.
      rewrite lookup_mproj_hifc, decide_False in Ek by (intros [_ ?]%elem_of_difference; done).
      rewrite lookup_insert_ne in Ek by (intros ->; done).
      rewrite lookup_hfst, EΞ1a, lookup_insert_ne in Ek by (intros ->; done).
      rewrite lookup_union in Ek. destruct (Σr !! k) as [v|] eqn:Er.
      { exfalso. apply (HΣC k); [apply DrΣ; by eapply elem_of_dom_2|done]. }
      rewrite lookup_hfst. destruct (Ξa2 !! k) as [he|] eqn:Ea.
      - rewrite (map_lookup_filter_Some_2 _ _ _ _ Ea) in Ek by done. simpl in Ek |- *. rewrite Ek. by destruct (Σe !! k).
      - rewrite map_lookup_filter_None_2 in Ek by (by left). simpl in Ek |- *. rewrite Ek. by destruct (Σe !! k). }
    assert (∀ o v, mproj Ψout !! o = Some v → ech o ∈ Cp → Θe !! o = Some v) as HΨΘ.
    { intros o v A Hp. rewrite EΨout in A. apply lookup_union_Some_raw in A as [A|[_ A]]; [|done].
      exfalso. apply (HΣC o); [by apply DvΣ; eapply elem_of_dom_2|done]. }
    assert (∀ k en, Ψout !! k = Some en → ech k ∈ Cp → Θe !! k = Some en.1) as HΨΘ'.
    { intros k en E Hc. apply HΨΘ; [by rewrite lookup_mproj, E|done]. }
    assert (∀ k, k ∈ dom Θe → Σe !! k = None) as HΘΣ.
    { intros k Hk'. apply not_elem_of_dom. intros A. apply Ss2 in A as [_ A]. done. }
    assert (∀ k, k ∈ dom Ψout ↔ k ∈ dom Ψout) as HΨd by (intros k; done).
    assert (∀ k, k ∈ dom Ψout → ech k ∈ Cp → k ∈ dom Θe) as HfΘ by (intros k ? ?; by apply HΘx).
    (* the restricted channels the receive closes *)
    set (K := ifc_closed Σ1' Θ2) in *.
    assert (∀ c, c ∈ K ↔ c ∈ Cp ∧ c ∈ mchans (dom Ψout)) as HK.
    { intros c. split.
      - intros Hc. split; [rewrite <-Erb; by apply elem_of_union_r|].
        unfold K in Hc. apply closed_elem' in Hc as (o & Ho & <- & _). unfold mchans. rewrite <-Hfw.
        apply elem_of_map_2. apply elem_of_union. by apply DΘ2.
      - intros [Hc Hw']. rewrite <-Erb in Hc. apply elem_of_union in Hc as [Hc|Hc]; [|done]. exfalso.
        apply elem_of_difference in Hc as [Hc _]. apply elem_of_difference in Hc as [_ Hc]. done. }
    (* the held ends after p's receive *)
    set (ΞU := <[b' := (j, ((S', x‾⁺), (mj.1, mj)))]> (hlmax j {[b']} Ξ1) ∪ ((λ en, (j, en)) <$> Ψout)).
    set (ΞR := hforget K ΞU).
    assert (∀ k, k ≠ b → k ≠ b' → ΞU !! k =
      if decide (k ∈ dom Ψout) then (λ en, (j, en)) <$> Ψout !! k else hlmax j {[b']} Ξa2 !! k) as LU.
    { intros k N1 N2. unfold ΞU. rewrite lookup_union, lookup_fmap, lookup_insert_ne by (by apply not_eq_sym).
      rewrite !lookup_hlmax, EΞ1a, lookup_insert_ne by (by apply not_eq_sym).
      destruct (decide (k ∈ dom Ψout)) as [Hk'|Hk'].
      - rewrite map_lookup_filter_None_2 by (right; intros ? _; simpl; tauto). simpl. by destruct (Ψout !! k).
      - assert (Ψout !! k = None) as -> by (apply not_elem_of_dom; done).
        destruct (Ξa2 !! k) as [he|] eqn:Ea.
        + rewrite (map_lookup_filter_Some_2 _ _ _ _ Ea) by done. done.
        + rewrite map_lookup_filter_None_2 by (by left). done. }
    assert (ΞU !! b = Some (i, ((S, x⁺), (ti.1, ti)))) as LUb.
    { unfold ΞU. rewrite lookup_union, lookup_fmap, lookup_insert_ne by done. rewrite lookup_hlmax, EΞ1a, lookup_insert_eq. simpl.
      rewrite decide_False by (simpl; intros [? _]; by apply Hij). by destruct (Ψout !! b). }
    assert (ΞU !! b' = Some (j, ((S', x‾⁺), (mj.1, mj)))) as LUb'.
    { unfold ΞU. rewrite lookup_union, lookup_fmap, lookup_insert_eq. by destruct (Ψout !! b'). }
    assert (ΞR !! b = Some (i, ((S, x⁺), (ti.1, ti)))) as LRb.
    { unfold ΞR. rewrite hforget_lookup_ifc; [done|]. intros A. apply HK in A as [A _]. done. }
    assert (ΞR !! b' = Some (j, ((S', x‾⁺), (mj.1, mj)))) as LRb'.
    { unfold ΞR. rewrite hforget_lookup_ifc; [done|]. intros A. apply HK in A as [A _]. done. }
    assert (∀ k, k ∈ dom ΞU → k ∈ dom Ξ ∨ ech k ∈ Cp) as HUd.
    { intros k Hk'. destruct (decide (k = b)) as [->|N1]; [left; by eapply elem_of_dom_2|].
      destruct (decide (k = b')) as [->|N2]; [left; by eapply elem_of_dom_2|].
      apply elem_of_dom in Hk' as [he Ek]. rewrite LU in Ek by done. destruct (decide (k ∈ dom Ψout)) as [Hkw|Hkw].
      - destruct (Hwi k Hkw) as [[? Ek']|[_ ?]]; [left; by eapply elem_of_dom_2|by right].
      - rewrite lookup_hlmax in Ek. destruct (Ξa2 !! k) as [he2|] eqn:E2; [|done].
        destruct (Ξa !! k) as [ha|] eqn:Ea.
        + left. rewrite <-(hlow_dom _ _ _ _ HLa). by eapply elem_of_dom_2.
        + right. by destruct (proj2 Hra k he2 E2 Ea) as [? _]. }
    assert (∀ (X : held), (∀ k, k ∈ dom X → k ∈ dom Ξ ∨ ech k ∈ Cp) → kinj h X) as Kof.
    { intros X HX0. apply (kinj_of_inj h (pheld Σ p)); [exact hinj|]. intros k Hk'. by apply HPh, HX0. }
    assert (kinj h ΞR) as KR.
    { apply Kof. intros k Hk'. apply HUd. by apply (dom_hforget K ΞU). }
    assert (mproj (hifc Cp ΞR) = Σ2) as EΣR.
    { unfold ΞR. rewrite hifc_hforget by (intros c Hc; by apply HK in Hc as [? _]).
      apply map_eq. intros k. rewrite lookup_mproj_hifc. unfold Σ2.
      destruct (decide (k = b)) as [->|N1].
      { rewrite decide_False by done. by rewrite lookup_hfst, LUb, lookup_insert_ne, lookup_insert_eq by done. }
      destruct (decide (k = b')) as [->|N2].
      { rewrite decide_False by done. by rewrite lookup_hfst, LUb', lookup_insert_eq. }
      rewrite !lookup_insert_ne by (by apply not_eq_sym). rewrite lookup_hfst, LU by done.
      case_decide as Hkc.
      - symmetry. apply not_elem_of_dom. intros Hk'. by apply (HΣC k Hk').
      - destruct (decide (k ∈ dom Ψout)) as [Hkw|Hkw].
        + assert (k ∈ dom Ψout) as [en Ek]%elem_of_dom by (by apply HΨd).
          rewrite Ek. simpl. assert (mproj Ψout !! k = Some en.1) as Ek' by (by rewrite lookup_mproj, Ek).
          rewrite EΨout in Ek'. apply lookup_union_Some_raw in Ek' as [Ek'|[_ Ek']].
          * symmetry. by apply Lv in Ek' as [? _].
          * exfalso. apply Hkc. by apply HΘe; eapply elem_of_dom_2.
        + rewrite <-lookup_hfst, hfst_hlmax, lookup_hfst, (hopen_out _ _ _ _ k Hra Hkc), <-lookup_hfst, (hfst_hlow _ _ _ _ HLa).
          by rewrite lookup_mproj_hifc, decide_False by done. }
    (* p's receive *)
    assert (∀ o en, Ψout !! o = Some en → fle en.2.1 en.2.2.1 ∧ is_Some en.2.2.1) as Hwf2.
    { intros o en E. assert (o ∈ dom Ψout) as Ho by (by eapply elem_of_dom_2).
      destruct (Hwi o Ho) as [[en0 E0]|[Nd Hc0]].
      - destruct (Hso o en0 E0 Ho) as (S1 & a' & Eo & _ & Ha'). rewrite Eo in E. injection E as <-.
        destruct (hk_cap Hk0 o en0) as (_ & C1 & C2); [unfold hview; by rewrite lookup_fmap, E0|]. simpl.
        split; [|done]. destruct Ha' as [[_ ?]|Ha']; [done|]. eapply fle_trans; [apply flt_fle, Ha'|done].
      - unfold hidden in Hun. exact (Hun o en Hc0 Nd E). }
    assert (∀ e0 u, e0 ∈ dom Ψout → u ∈ dom Ξ → edual e0 = u → ech e0 ∈ Cp) as HeC.
    { intros e0 u He0 Hu Eu. destruct (Hwi e0 He0) as [[? Ee]|[_ ?]]; [|done].
      apply Hrs; [by eapply elem_of_dom_2|by rewrite Eu]. }
    assert (∀ k he, Ξa !! k = Some he → ∃ he0, Ξ !! k = Some he0 ∧ he0.2.1 = he.2.1 ∧ he0.2.2.2 = he.2.2.2) as Hab.
    { intros k he E. destruct (hshD_hlow id {[ech k]} _ _ _ _ HLa k _ E) as (he0 & ? & ? & ?); [by apply elem_of_singleton|].
      by exists he0. }
    assert (mrecv_ok (<[b' := ((S', x‾⁺), (mj.1, mj))]> (hview Ξ1)) Ψout) as Hmr.
    { intros e0 en en' E0 E0'.
      assert (e0 ∈ dom Ψout) as He0 by (by apply HΨd; eapply elem_of_dom_2).
      apply lookup_union_Some_raw in E0' as [A|[A0 A]].
      - apply lookup_insert_Some in A as [[Eb _]|[Nb1 A]].
        { exfalso. apply Nb'. rewrite Eb, ech_edual. apply (HeC e0 b' He0); [by eapply elem_of_dom_2|by rewrite Eb]. }
        unfold hview in A. rewrite lookup_fmap in A. destruct (Ξ1 !! edual e0) as [h1|] eqn:F1; [|done].
        injection A as <-. pose proof F1 as F1o.
        assert (edual e0 ≠ b) as Ne0.
        { intros Eb. apply Nb. rewrite <-Eb, ech_edual. apply (HeC e0 b He0); [by eapply elem_of_dom_2|done]. }
        rewrite EΞ1a, lookup_insert_ne in F1 by (by apply not_eq_sym). apply map_lookup_filter_Some in F1 as [F1 Ne1].
        simpl in Ne1.
        assert (ech e0 ∈ Cp) as Hc0.
        { destruct (Ξa !! edual e0) as [ha|] eqn:Ea.
          - apply (HeC e0 (edual e0) He0); [|done]. rewrite <-(hlow_dom _ _ _ _ HLa). by eapply elem_of_dom_2.
          - rewrite <-ech_edual. by destruct (proj2 Hra _ _ F1 Ea) as [? _]. }
        assert (edual e0 ∈ dom Σe) as [v Ev]%elem_of_dom.
        { apply Ss2. rewrite edual_edual. split; [by apply HfΘ|]. intros A. apply HΘx in A as [A _]. done. }
        pose proof (HΣe (edual e0) Ne1 ltac:(by rewrite ech_edual) ltac:(rewrite ech_edual; by apply Hfch)) as Hst.
        rewrite Ev, lookup_hfst, F1 in Hst. simpl in Hst. injection Hst as Hst.
        pose proof (Hdu e0 en.1.1 en.1.2 h1.2.1.1 h1.2.1.2 ltac:(by rewrite (HΨΘ' e0 en E0 Hc0); destruct en as [[? ?] ?])
          ltac:(apply lookup_union_Some_l; rewrite Ev, <-Hst; by destruct h1 as [? [[? ?] ?]])) as Hsd.
        destruct (Ξa !! edual e0) as [ha|] eqn:Ea.
        + left. split; [|exact Hsd].
          destruct (proj1 Hra _ _ Ea) as (So & E2 & _). rewrite F1 in E2. injection E2 as ->.
          destruct (Hab _ _ Ea) as (hx & Ehx & _ & Thx).
          assert (e0 ∈ dom Ξ) as [[t0 en0] Ee0]%elem_of_dom.
          { rewrite <-(edual_edual e0). apply (hk_restr Hk0); [by rewrite ech_edual|by eapply elem_of_dom_2]. }
          destruct (Hwi e0 He0) as [[en1 Ee1]|[Nd _]]; [|exfalso; apply Nd; by eapply elem_of_dom_2].
          rewrite Ee0 in Ee1. injection Ee1 as -> <-.
          destruct (Hso e0 en0 Ee0 He0) as (S6 & a0 & Eo & _). rewrite Eo in E0. injection E0 as <-. simpl.
          rewrite <-Thx. apply (hk_tsum Hk0 e0 en0 hx.2); [done|unfold hview; by rewrite lookup_fmap, Ee0|unfold hview; by rewrite lookup_fmap, Ehx].
        + assert (e0 ∉ dom Ξ) as Nd0.
          { intros B. apply not_elem_of_dom in Ea. apply Ea. rewrite (hlow_dom _ _ _ _ HLa). by apply (hk_restr Hk0). }
          unfold hidden in Hupr. destruct (Hupr e0 en Hc0 Nd0 E0) as [Ii|Tp].
          * right. split; [exact Ii|]. by apply (Hid _ _ Hsd).
          * left. split; [|exact Hsd]. apply Tp. apply lookup_union_Some_l. unfold hview. by rewrite lookup_fmap, F1o.
      - assert (edual e0 ∈ dom Ψout) as He1 by (by apply HΨd; eapply elem_of_dom_2).
        destruct (Hwi e0 He0) as [[en0 Ee]|[Nd Hc]].
        + destruct (Hwi (edual e0) He1) as [[en1 Ee1]|[Nd1 Hc1']].
          * assert (ech e0 ∈ Cp) as Hc0 by (apply Hrs; by eapply elem_of_dom_2).
            destruct (Hso e0 en0 Ee He0) as (S6 & a0 & Eo & _). rewrite Eo in E0. injection E0 as <-.
            destruct (Hso _ en1 Ee1 He1) as (S7 & a1 & Eo1 & _). rewrite Eo1 in A. injection A as <-.
            left. split.
            -- simpl. apply (hk_tsum Hk0 e0 en0 en1); [done|unfold hview; by rewrite lookup_fmap, Ee|unfold hview; by rewrite lookup_fmap, Ee1].
            -- simpl. apply (Hdu e0 S6 en0.1.2 S7 en1.1.2).
               ++ apply HΨΘ; [by rewrite lookup_mproj, Eo|done].
               ++ apply lookup_union_Some_raw. right. split.
                  ** apply HΘΣ. apply HfΘ; [done|by rewrite ech_edual].
                  ** apply HΨΘ; [by rewrite lookup_mproj, Eo1|by rewrite ech_edual].
          * exfalso. apply Nd1. apply (hk_restr Hk0); [by rewrite <-ech_edual|by eapply elem_of_dom_2].
        + unfold hidden in Hupr.
          assert (ssub (dual en.1.1) en'.1.1) as Hsd'.
          { destruct en as [[Sx yx] fx], en' as [[Sy yy] fy]. simpl. apply (Hdu e0 Sx yx Sy yy).
            - by rewrite (HΨΘ' e0 _ E0 Hc).
            - apply lookup_union_Some_raw. right. split; [apply HΘΣ, HfΘ; [exact He1|by rewrite ech_edual]|].
              by rewrite (HΨΘ' (edual e0) _ A ltac:(by rewrite ech_edual)). }
          destruct (Hupr e0 en Hc Nd E0) as [Ii|Tp].
          * right. split; [exact Ii|]. by apply (Hid _ _ Hsd').
          * left. split; [|exact Hsd']. apply Tp. rewrite lookup_union_r; [exact A|].
            unfold hview. rewrite lookup_fmap, EΞ1a, lookup_insert_ne.
            -- rewrite map_lookup_filter_None_2; [done|]. right. intros ? _. simpl. intros B. by apply B.
            -- intros Eb. apply Nb. rewrite Eb, ech_edual. done. }
    (* the fused pair after the message *)
    assert (¬ idle S0) as Hl0 by (eapply idle_unfold_ne; [exact U0|done]).
    assert (¬ idle S0') as Hl0' by (eapply idle_unfold_ne; [exact U0'|done]).
    pose proof (mpairi_live _ _ (HzN NN HN b b' _ _ HD Ebb Ebi Ebj) Hl0) as Hpr0.
    pose proof (mpair_msg S0 x ai ti m U S S0' (x‾) aj mj m U' S' (x⁺) (x‾⁺) Hpr0 U0 U0') as Hpr.
    assert (crT U U') as HcrT.
    { destruct Hpr0 as [_ Hs']. simpl in Hs'.
      destruct (MRedex.ssub_unfold_rcv _ _ _ _ _ Hs' U0') as (T' & S4 & UT & HT' & _).
      rewrite <-dual_unfoldS, U0 in UT. simpl in UT. injection UT. intros; subst. done. }
    (* the ghost step of p from q's update of the message to p's held ends *)
    (* q's message acquires again the released ends that p holds after its receive *)
    set (Ξn := filter (λ oe : cend * hentry, oe.1 ∉ dom Ξ) ΞR).
    set (Yp := <[b := (i, ((sres, x⁺), (ti.1, ti)))]> (<[b' := (j, ((sres, x‾⁺), (mj.1, mj)))]> (Ξc ∪ Ξn))).
    set (ΞR' := <[b := (i, ((sres, x⁺), (ti.1, ti)))]> (<[b' := (j, ((sres, x‾⁺), (mj.1, mj)))]> ΞR)).
    assert (∀ k, k ≠ b → k ≠ b' → k ∈ dom Ξ → Yp !! k = Ξc !! k) as LY.
    { intros k N1 N2 Hk'. unfold Yp. rewrite !lookup_insert_ne by (by apply not_eq_sym).
      apply lookup_union_l. unfold Ξn. rewrite map_lookup_filter. destruct (ΞR !! k); simpl; [|done].
      rewrite option_guard_False; [done|]. simpl. tauto. }
    assert (∀ k, k ∉ dom Ξ → Yp !! k = ΞR !! k) as LYn.
    { intros k Nk. assert (k ≠ b ∧ k ≠ b') as [N1 N2] by (split; intros ->; apply Nk; by eapply elem_of_dom_2).
      unfold Yp. rewrite !lookup_insert_ne by (by apply not_eq_sym).
      rewrite lookup_union_r by (apply not_elem_of_dom; by rewrite DΞc).
      unfold Ξn. rewrite map_lookup_filter. destruct (ΞR !! k); simpl; [|done]. by rewrite option_guard_True. }
    assert (∀ k, k ≠ b → k ≠ b' → ΞR' !! k = ΞR !! k) as LR'.
    { intros k N1 N2. unfold ΞR'. by rewrite !lookup_insert_ne by (by apply not_eq_sym). }
    assert (∀ k, k ∉ dom Ψout → Ξc !! k = Ξb !! k) as LCn.
    { intros k Hk'. rewrite LC. destruct (Ξb !! k); simpl; [by rewrite decide_False|done]. }
    assert (∀ k, k ∈ dom Yp → k ∈ dom Ξ ∨ ech k ∈ Cp) as DYp.
    { intros k Hk'. destruct (decide (k ∈ dom Ξ)) as [|Nk]; [by left|]. apply elem_of_dom in Hk' as [he Ek].
      rewrite LYn in Ek by done. apply HUd. apply (dom_hforget K ΞU). by eapply elem_of_dom_2. }
    assert (hghost Cp Yp ΞR') as HG.
    { apply hghost_crit.
      - intros k he' E.
        destruct (decide (k = b)) as [->|N1].
        { unfold ΞR' in E. rewrite lookup_insert_eq in E. unfold Yp. by rewrite lookup_insert_eq. }
        destruct (decide (k = b')) as [->|N2].
        { unfold ΞR' in E. rewrite lookup_insert_ne, lookup_insert_eq in E by done.
          unfold Yp. by rewrite lookup_insert_ne, lookup_insert_eq by done. }
        rewrite LR' in E by done.
        destruct (decide (k ∈ dom Ξ)) as [Hkd|Nkd]; [|by rewrite LYn].
        rewrite (LY k N1 N2 Hkd).
        unfold ΞR in E. rewrite lookup_hforget, LU in E by done.
        destruct (decide (k ∈ dom Ψout)) as [Hkw|Hkw].
        + assert (k ∈ dom Ψout) as [enk Ek]%elem_of_dom by (by apply HΨd). rewrite Ek in E. simpl in E.
          destruct (Hwi k Hkw) as [[en0 E0]|[Nk Hck]].
          * assert (Ξa !! k = Some (i, en0)) as Ea0.
            { destruct HLa as (_ & Hk' & _). apply (Hk' k _ E0). right. by apply elem_of_union_r. }
            rewrite LC. unfold Ξb. rewrite lookup_hlmax, Ea0. simpl.
            rewrite (decide_True _ _ Hkw), (decide_False _ _ (λ A, Hij (proj1 A))), Ek. simpl.
            destruct (Hso k en0 E0 Hkw) as (Sk & a' & Ek' & HSk & _). rewrite Ek in Ek'. injection Ek' as ->. simpl in E.
            destruct (decide (ech k ∈ Cp)) as [Hc|Hc].
            -- assert (ech k ∈ K) as HkK by (apply HK; split; [done|by apply Hfch]).
               rewrite (decide_True _ _ HkK) in E.
               destruct (decide (idle Sk)); [done|]. injection E as <-.
               destruct en0 as [[S1 y1] f1]. pose proof (hk_shape Hk0 k i S1 y1 f1 Hc E0) as ->. done.
            -- assert (ech k ∉ K) as HkK by (intros A; apply HK in A as [A _]; done).
               rewrite (decide_False _ _ HkK) in E. injection E as <-.
               rewrite (HSk Hc). by destruct en0 as [[? ?] [? ?]].
          * exfalso. by apply Nk.
        + rewrite <-lookup_hforget in E.
          destruct (Ξa !! k) as [[t [[Sa ya] fa]]|] eqn:Ea.
          * rewrite LCn by done.
            destruct (proj1 Hra k _ Ea) as (Sk & E2 & HSk). simpl in E2, HSk.
            apply (hforget_hlmax_same K j {[b']} Ξa Ξa2 k t Sa Sk ya fa he' Ea E2); [|exact E].
            destruct HSk as [(Hc & Hf' & _)| ->].
            -- apply (λ H, proj2 (ech_mchans k (dom Ψout)) (or_intror H)) in Hf'. right. split; [by apply HK|exact (Hsa k _ Ea Hc)].
            -- left. split; [done|]. intros A. apply HK in A as [A _]. exact (Hsa k _ Ea A).
          * exfalso. apply not_elem_of_dom in Ea. rewrite (hlow_dom _ _ _ _ HLa) in Ea. done.
      - intros k he E Hnn.
        destruct (decide (k = b)) as [->|N1]; [unfold ΞR' in Hnn; by rewrite lookup_insert_eq in Hnn|].
        destruct (decide (k = b')) as [->|N2]; [unfold ΞR' in Hnn; by rewrite lookup_insert_ne, lookup_insert_eq in Hnn by done|].
        rewrite LR' in Hnn by done.
        destruct (decide (k ∈ dom Ξ)) as [Hkd|Nkd]; [|exfalso; rewrite LYn in E by done; by rewrite E in Hnn].
        rewrite (LY k N1 N2 Hkd) in E.
        unfold ΞR in Hnn. rewrite lookup_hforget, LU in Hnn by done.
        destruct (decide (k ∈ dom Ψout)) as [Hkw|Hkw].
        + assert (k ∈ dom Ψout) as [enk Ek]%elem_of_dom by (by apply HΨd). rewrite Ek in Hnn. simpl in Hnn.
          destruct (decide (ech k ∈ K)) as [HkK|HkK]; [|done].
          destruct (decide (idle enk.1.1)) as [Hik|]; [|done].
          apply HK in HkK as [Hck _]. split; [done|].
          assert (Θe !! k = Some enk.1) as Θk by (by apply HΨΘ').
          assert (edual k ∈ dom Ξ) as Hkd' by (by apply (hk_restr Hk0)).
          assert (ech (edual k) ∈ Cp) as Hck' by (by rewrite ech_edual).
          assert (ech (edual k) ∈ K) as HkK' by (apply HK; split; [done|rewrite ech_edual; by apply Hfch]).
          destruct (HnbC (edual k) Hck') as [M1 M2]. rewrite LR' by done.
          unfold ΞR. rewrite lookup_hforget, LU by done.
          destruct (decide (edual k ∈ dom Ψout)) as [Hkw'|Hkw'].
          * assert (edual k ∈ dom Ψout) as [enk' Ek']%elem_of_dom by (by apply HΨd). rewrite Ek'. simpl.
            assert (Θe !! edual k = Some enk'.1) as Θk' by (by apply HΨΘ').
            assert (ssub (dual enk.1.1) enk'.1.1) as Hsd.
            { apply (Hdu k enk.1.1 enk.1.2 enk'.1.1 enk'.1.2); [by rewrite Θk; destruct enk as [[? ?] ?]|].
              rewrite lookup_union, (HΘΣ (edual k) ltac:(by apply HfΘ)), Θk'. simpl. by destruct enk' as [[? ?] ?]. }
            rewrite (decide_True _ _ HkK'), (decide_True _ _ (proj1 (Hid _ _ Hsd) Hik)). done.
          * assert (edual k ∈ dom Σe) as [[S2' y2'] Ese]%elem_of_dom.
            { apply Ss2. rewrite edual_edual. split; [by apply HfΘ|]. intros A. apply HΘx in A as [A _]. done. }
            assert (ssub (dual enk.1.1) S2') as Hsd.
            { apply (Hdu k enk.1.1 enk.1.2 S2' y2'); [by rewrite Θk; destruct enk as [[? ?] ?]|]. by apply lookup_union_Some_l. }
            pose proof (HΣe (edual k) Hkw' Hck' ltac:(rewrite ech_edual; by apply Hfch)) as Hst.
            rewrite Ese, lookup_hfst in Hst. destruct (Ξa2 !! edual k) as [[t2 [[S2 y2] fm2]]|] eqn:E2; [|done].
            simpl in Hst. injection Hst as <- <-.
            rewrite <-lookup_hforget.
            apply (hforget_hlmax_none K j {[b']} Ξa2 (edual k) t2 S2 y2 fm2 E2). split; [done|]. by apply (Hid _ _ Hsd).
        + rewrite <-lookup_hforget in Hnn.
          destruct (Ξa !! k) as [[t [[Sa ya] fa]]|] eqn:Ea.
          2:{ exfalso. apply not_elem_of_dom in Ea. rewrite (hlow_dom _ _ _ _ HLa) in Ea. done. }
          destruct (proj1 Hra k _ Ea) as (Sk & E2 & HSk). simpl in E2, HSk.
          apply (hforget_hlmax_none K j {[b']} Ξa2 k t Sk ya fa E2) in Hnn as [HkK HiK].
          destruct HSk as [(Hc & Hf' & _)| ->].
          2:{ exfalso. assert (ech k ∈ Cp) as Hc by (by apply HK in HkK as [? _]).
              pose proof (Hsa k _ Ea Hc) as Es. simpl in Es. subst Sa. by apply sres_live. }
          apply (λ H, proj2 (ech_mchans k (dom Ψout)) (or_intror H)) in Hf'.
          split; [done|].
          pose proof (Hfdu k Hf' Hkw) as Hkw'.
          assert (edual k ∈ dom Ψout) as [enk' Ek']%elem_of_dom by (by apply HΨd).
          assert (ech (edual k) ∈ Cp) as Hck' by (by rewrite ech_edual).
          assert (ech (edual k) ∈ K) as HkK' by (apply HK; split; [done|by rewrite ech_edual]).
          assert (Θe !! edual k = Some enk'.1) as Θk' by (by apply HΨΘ').
          assert (k ∈ dom Σe) as [[S2' y2'] Ese]%elem_of_dom.
          { apply Ss2. split; [by apply HfΘ|]. intros A. apply HΘx in A as [A _]. done. }
          pose proof (HΣe k Hkw Hc Hf') as Hst. rewrite Ese, lookup_hfst, E2 in Hst. simpl in Hst. injection Hst as <- <-.
          assert (ssub (dual enk'.1.1) Sk) as Hsd.
          { apply (Hdu (edual k) enk'.1.1 enk'.1.2 Sk ya); [by rewrite Θk'; destruct enk' as [[? ?] ?]|].
            rewrite edual_edual. by apply lookup_union_Some_l. }
          destruct (HnbC (edual k) Hck') as [M1 M2]. rewrite LR' by done.
          unfold ΞR. rewrite lookup_hforget, LU, (decide_True _ _ Hkw'), Ek' by done. simpl.
          rewrite (decide_True _ _ HkK'), (decide_True _ _ (proj2 (Hid _ _ Hsd) HiK)). done. }
    (* the ghost step of q *)
    assert (∀ k, k = b ∨ k = b' ∨ k ∈ dom ΞR → k ∈ dom Ξ ∨ ech k ∈ Cp) as HdomI.
    { intros k [->|[->|Hk']]; [left; by eapply elem_of_dom_2|left; by eapply elem_of_dom_2|].
      apply HUd. by apply (dom_hforget K ΞU). }
    assert (kinj h (<[b' := (j, ((sres, x‾⁺), (mj.1, mj)))]> ΞR)) as KR1.
    { apply Kof. intros k Hk'. apply HdomI. rewrite dom_insert_L, elem_of_union, elem_of_singleton in Hk'. tauto. }
    assert (kinj h ΞR') as KR'.
    { apply Kof. intros k Hk'. apply HdomI. unfold ΞR' in Hk'. rewrite !dom_insert_L, !elem_of_union, !elem_of_singleton in Hk'. tauto. }
    pose proof (hghost_fuse Cp Cq D h Yp ΞR' (pheld Σ p) hinj
      ltac:(intros o [Ho|Ho]; apply HPh; [by apply DYp|by right]) Hd Hchp HCpq HDc HG) as HGq.
    assert (hforget D (gren h ΞR') = <[h b := (i, ((sres, x⁺), (ti.1, ti)))]> (<[h b' := (j, ((sres, x‾⁺), (mj.1, mj)))]>
      (hforget D (gren h ΞR)))) as EGR'.
    { unfold ΞR'. rewrite (gren_insert h _ b _ KR'), (gren_insert h _ b' _ KR1), !hforget_insert_sres. done. }
    assert (h b ≠ h b') as Nhb.
    { intros E. apply (edual_ne (h b)). by rewrite <-Ebb, E. }
    assert (gren h ΞR !! h b = Some (i, ((S, x⁺), (ti.1, ti)))) as GRb by (by apply gren_lookup).
    assert (gren h ΞR !! h b' = Some (j, ((S', x‾⁺), (mj.1, mj)))) as GRb' by (by apply gren_lookup).
    assert (gren h ΞR = <[h b := (i, ((S, x⁺), (ti.1, ti)))]> (<[h b' := (j, ((S', x‾⁺), (mj.1, mj)))]> (gren h ΞR))) as EG.
    { by rewrite (insert_id _ _ _ GRb'), (insert_id _ _ _ GRb). }
    assert (ech (h b') ∈ D) as HD' by (by rewrite Ebb, ech_edual).
    exists (hforget D (gren h ΞR)). split.
    { exists (hforget D (gren h Yp)). split.
      - apply (hstep_fsync_send Cp Cq D h i j b b' w' (dom Ψout) Ξ Ξa Ξb Ξc Ξn S0 x ai ti S0' (x‾) aj mj (pheld Σ p));
          [exact hinj|exact HPh| |apply Hd|exact HCpq|apply HDq|done|done|done|by intros _|exact Hwi|exact HLa|exact HLb|exact HM|].
        2:{ intros k Hk'. unfold Ξn in Hk'. apply elem_of_dom in Hk' as [he Ek].
            apply map_lookup_filter_Some in Ek as [Ek Nk]. simpl in Nk.
            assert (k ≠ b ∧ k ≠ b') as [N1 N2] by (split; intros ->; apply Nk; by eapply elem_of_dom_2).
            assert (k ∈ dom ΞU) as HkU by (apply (dom_hforget K ΞU); by eapply elem_of_dom_2).
            split_and!; [by destruct (HUd k HkU)| |done].
            apply elem_of_dom in HkU as [hu Eu]. rewrite LU in Eu by done.
            destruct (decide (k ∈ dom Ψout)) as [Hkw|Hkw]; [by apply Hfch|].
            rewrite lookup_hlmax in Eu. destruct (Ξa2 !! k) as [h2|] eqn:E2; [|done].
            destruct (Ξa !! k) as [ha|] eqn:Ea.
            - exfalso. apply Nk. rewrite <-(hlow_dom _ _ _ _ HLa). by eapply elem_of_dom_2.
            - destruct (proj2 Hra k h2 E2 Ea) as (_ & Hf' & _). apply ech_mchans. by right. }
        intros e0 He0. destruct (Hwi e0 He0) as [Hh0|[_ Hc0]]; [apply (held_pheld (Cp, M) Ξ); by eapply holds_dom|by right].
      - change (cghost Cq (EvSync i j (SSend (h b) w'))) with Cq.
        rewrite EG. destruct (decide (idle S)) as [HiS|HiS].
        + assert (idle S') as HiS' by (by apply (mpair_idle _ _ Hpr)).
          assert (hforget D (<[h b := (i, ((S, x⁺), (ti.1, ti)))]> (<[h b' := (j, ((S', x‾⁺), (mj.1, mj)))]> (gren h ΞR))) =
            filter (λ oe : cend * hentry, ech oe.1 ≠ ech (h b)) (hforget D (gren h ΞR'))) as ->.
          { rewrite EGR', (hforget_insert_idle D _ (h b) (i, ((S, x⁺), (ti.1, ti))) HD HiS), (hforget_insert_idle D _ (h b') (j, ((S', x‾⁺), (mj.1, mj))) HD' HiS').
            apply map_eq. intros k. rewrite map_lookup_filter.
            destruct (decide (ech k = ech (h b))) as [Ek|Ek].
            - symmetry in Ek. apply ech_eq in Ek as [-> | ->].
              + rewrite lookup_delete_eq, lookup_insert_eq. simpl. rewrite option_guard_False; [done|simpl; tauto].
              + rewrite <-Ebb, lookup_delete_ne, lookup_delete_eq by done. rewrite lookup_insert_ne, lookup_insert_eq by done.
                simpl. rewrite option_guard_False; [done|]. simpl. rewrite Ebb, ech_edual. tauto.
            - assert (k ≠ h b ∧ k ≠ h b') as [K1 K2] by (split; intros ->; apply Ek; [done|by rewrite Ebb, ech_edual]).
              rewrite !lookup_delete_ne, !lookup_insert_ne by (by apply not_eq_sym).
              destruct (hforget D (gren h ΞR) !! k); simpl; [|done]. by rewrite option_guard_True. }
          apply hghost_release; [by apply HDq|exact HGq].
        + assert (¬ idle S') as HiS' by (intros A; apply HiS; by apply (mpair_idle _ _ Hpr)).
          rewrite (hforget_insert_live D _ (h b) _ _ _ _ HD HiS), (hforget_insert_live D _ (h b') _ _ _ _ HD' HiS'), <-EGR'.
          exact HGq. }
    intros jj Hjj. destruct (lvl_split jj Hjj) as (L1 & L2 & L3 & L4 & L5).
    pose proof (lvl_cost Xs n _ _ _ _ _ _ HXP AP L1) as P1.
    destruct (Pm_clauses κ cm _ _ _ _ _ L2 P1 W1 (wext_refl W1)) as (_ & _ & _ & _ & _ & H3' & _).
    destruct (H3' _ _ _ _ St2) as (S0'' & x'' & fm'' & m'' & U'' & S''' & LbΨ'' & U0'' & HW1 & AR).
    simpl in LbΨ''. pose proof LbΨ'' as LbΞ''. apply lookup_hifc_Some in LbΞ'' as [_ [t'' L'']].
    rewrite E1j in L''. injection L'' as <- <- <- <-.
    rewrite U0' in U0''. injection U0'' as <- <- <-.
    (* p's receive pays on the held ends after p's send, acquired ones included *)
    rewrite HN in HW1. cbn [cnt] in HW1. destruct HW1 as [Ξw1 HLw1].
    assert (hpay j {[b']} Ξ1) as Hp1 by exact (hpay_of_hlow _ _ _ _ HLw1).
    assert (hrecv K j b' Ψout Ξ1 ΞR) as Hrv.
    { exists S0', (x‾), aj, mj, m, U', S', (hlmax j {[b']} Ξ1). split_and!; [done|done|by apply hlmax_hlow|done|done]. }
    assert (Vm κ cm jj W1 Ψout (payload_at m U x) w) as HV0.
    { destruct AV as [A0 A1]. assert (ole (oadd jj (c_give κ)) n) as Lg by (eapply ole_trans; [|exact Hjj]; apply oadd_mono_r; lia).
      destruct (decide (c_give κ = 0)) as [Hz0|Hz0].
      - eapply Vm_down; [|by apply A0]. rewrite Hz0, oadd_0 in Lg. exact Lg.
      - apply A1; [done|exact (oadd_lt _ _ _ Hz0 Lg)|by left]. }
    assert (Vm κ cm jj W1 Ψout (payload_at m U' x‾) w) as HV.
    { rewrite payload_at_dual. by apply (Vm_payload_crT_cm κ cm m U U' x). }
    assert (Pm κ cm jj W1 ΞR T (Cp, <[j := g1]> (<[i := e1]> M))) as P2.
    { epose proof (AR jj Ψout ΞR _ L4) as P2. simpl in P2. rewrite Eenv, EΨout in P2. fold Θ2 in P2. fold K in P2.
      rewrite Erb in P2. apply P2.
      - rewrite DΨo. pose proof Hdj as X. set_solver.
      - split; [reflexivity|exact Hok2].
      - by rewrite EΣR, Erv.
      - rewrite HN. cbn [cnt]. split_and!; [intros o en E; by apply Hwf2 in E as [? _]|intros o en E; by apply Hwf2 in E as [_ ?]|exact Hmr|exact Hrv].
      - done. }
    destruct (pair_update b b' S S' (x⁺) (soup (<[j := g1]> (<[i := e1]> M)))
      (<[j := g1]> (<[i := e1]> M)) (<[j := g1']> (<[i := e1']> M'))) as (F & G & EΣq); try done.
    - apply mrel_insert; [apply mrel_insert; [apply Hr|done]|done].
    - apply (HL jj L5 W1 ΞR T (Cp, <[j := g1]> (<[i := e1]> M)) _ h D (hforget D (gren h ΞR)) P2).
      + simpl. rewrite EΣR. unfold Σ2. rewrite pt_dual_shift. exact F.
      + simpl. rewrite EΣR. unfold Σ2. rewrite pt_dual_shift. exact G.
      + apply hfz_of. intros N' HN'. rewrite HN in HN'. injection HN' as <-.
        set (X := <[b := (i, ((S0, x), (ai, ti)))]> (<[b' := (j, ((S0', x‾), (aj, mj)))]> ΞR)).
        assert (ΞR = <[b := (i, ((S, x⁺), (ti.1, ti)))]> (<[b' := (j, ((S', x‾⁺), (mj.1, mj)))]> X)) as EX.
        { apply map_eq. intros k. destruct (decide (k = b)) as [->|N1]; [by rewrite LRb, lookup_insert_eq|].
          destruct (decide (k = b')) as [->|N2]; [by rewrite LRb', lookup_insert_ne, lookup_insert_eq|].
          unfold X. by rewrite !lookup_insert_ne by (by apply not_eq_sym). }
        assert (∀ k, k ∈ dom X → k ∈ dom Ξ ∨ ech k ∈ Cp) as HXd.
        { intros k Hk'. apply HdomI. unfold X in Hk'. rewrite !dom_insert_L, !elem_of_union, !elem_of_singleton in Hk'. tauto. }
        rewrite EX. apply hdpairs_insert_pair.
        * by apply Kof.
        * unfold X. rewrite dom_insert_L. set_solver.
        * unfold X. rewrite !dom_insert_L. set_solver.
        * done.
        * apply (hdpairs_shD h D Ξ); [|exact (HzN NN HN)].
          intros k he' E HkD.
          destruct (decide (k = b)) as [->|N1]. { unfold X in E. rewrite lookup_insert_eq in E. injection E as <-. by eexists. }
          destruct (decide (k = b')) as [->|N2].
          { unfold X in E. rewrite lookup_insert_ne, lookup_insert_eq in E by done. injection E as <-. by eexists. }
          unfold X in E. rewrite !lookup_insert_ne in E by (by apply not_eq_sym).
          assert (ech k ∉ Cp) as Nk by (intros A; by apply (notD k A)).
          assert (ech k ∉ K) as NkK by (intros A; apply HK in A as [A _]; done).
          unfold ΞR in E. rewrite hforget_lookup_ifc, LU in E by done.
          destruct (decide (k ∈ dom Ψout)) as [Hkw|Hkw].
          -- destruct (Hwi k Hkw) as [[en0 E0]|[_ ?]]; [|done].
             destruct (Hso k en0 E0 Hkw) as (Sk & a' & Ek & HSk & _). rewrite Ek in E. simpl in E. injection E as <-.
             exists (i, en0). simpl. rewrite (HSk Nk). by destruct en0 as [[? ?] [? ?]].
          -- rewrite lookup_hlmax, (hopen_out _ _ _ _ k Hra Nk) in E.
             destruct (Ξa !! k) as [ha|] eqn:Ea; [|done]. simpl in E.
             destruct (Hab k ha Ea) as (he0 & E0 & F1 & F2). exists he0. split; [done|].
             injection E as <-. destruct (decide (ha.1 = j ∧ k ∉ {[b']} ∧ ¬ idle ha.2.1.1)); simpl; split; congruence.
        * left. exact Hpr.
      + apply hcrel_refl.
  Qed.

  Local Lemma at_cost_sync X Ψ' T' q' : (∀ jj, ole (oadd jj (c_give κ + c_take κ)) n → Pm κ cm jj W1 Ψ' T' q') →
    mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) X W1 Ψ' T' q'.
  Proof.
    intros H. split; [intros Hz0; pose proof (c_take_pos κ) as Ht; lia|]. intros _ jj Hjj. by apply H.
  Qed.

  Local Lemma tau_msg i j y w' e' e1' g' g1' : i ≠ j →
    M' !! i = Some e' → M' !! j = Some g' →
    tstep e' (LSess (SSend y w')) e1' → tstep g' (LSess (SRecv (edual y) w')) g1' →
    TAUq (EvSync i j (SSend y w')) (Cq, <[j := g1']> (<[i := e1']> M')).
  Proof.
    intros Hij Hi Hj Hse Hsg.
    destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hce).
    destruct (mrel_lookup_r R M M' j g' Hr Hj) as (g & Hg & Hcg).
    destruct (thread_back R e e' _ e1' Hce Hse) as (a & a' & Ha & Ha' & Har & Ho').
    destruct a'; simpl in Ho'; try done. destruct Ho' as [-> ->].
    destruct a as [| | | | |b w| | | | |od8]; simpl in Har; try done. destruct Har as [Rb Rw].
    destruct (thread_back R g g' _ g1' Hcg Hsg) as (c & c' & Hc & Hc' & Hcr & Hco').
    destruct c'; simpl in Hco'; try done. destruct Hco' as [-> Hw'].
    destruct c as [| | | |b'| | | | | |od7]; simpl in Hcr; try done.
    assert (is_val w) as Hw by (apply is_val_of_true; rewrite (crel_val _ _ _ Rw); by apply is_val_true).
    destruct (thread_fwd R e e' (ASend b w) (LSess (SSend b w)) (LSess (SSend y w')) e1' Hce Ha) as (e1 & Hs1 & Hc1); [done|done|done|].
    destruct (thread_fwd R g g' (ARecv b') (LSess (SRecv b' w)) (LSess (SRecv (edual y) w')) g1' Hcg Hc) as (g1 & Hs2 & Hc2); [done|done|done|].
    pose proof (subj_held i e _ e1 b He Hs1 eq_refl) as Hb.
    pose proof (subj_held j g _ g1 b' Hg Hs2 eq_refl) as Hb'.
    assert (y = h b) as Ey by (apply Rb, hd_of, Hb).
    assert (edual y = h b') as Ey' by (apply Hcr, hd_of, Hb').
    destruct (decide (ech y ∈ D)) as [HD|ND].
    - assert (ech b ∉ Cp) as Nb by (intros Hp; apply (notD b Hp); by rewrite <-Ey).
      assert (ech b' ∉ Cp) as Nb' by (intros Hp; apply (notD b' Hp); by rewrite <-Ey', ech_edual).
      assert (b ∈ dom Σ) as Hbd by (by destruct Hb).
      assert (b' ∈ dom Σ) as Hbd' by (by destruct Hb').
      destruct (cm_cases cm) as [Hcm|[N HN]].
      + exists W1, (hlift Σq). split_and!; [apply wext_refl|rewrite Hcm; simpl; rewrite mproj_hifc_hlift, EΣq0; [done|pose proof HCq as X; set_solver]|].
        simpl. apply at_cost_sync. intros jj Hjj.
        apply (self_msg i j b b' w e e1 e1' g g1 g1'); try done.
        * by rewrite <-Ey.
        * by rewrite <-Ey', <-Ey.
      + destruct (self_msg_some N i j b b' w w' e e1 e1' g g1 g1' HN Hij He Hg Hs1 Hs2 Rw Hc1 Hc2 Hbd Hbd')
          as (Ξq' & Ht & HP); [by rewrite <-Ey|by rewrite <-Ey', <-Ey|].
        exists W1, Ξq'. rewrite Ey. split_and!; [apply wext_refl|rewrite HN; exists Ξq'; split; [exact Ht|apply hrepoint_refl]|].
        apply at_cost_sync. exact HP.
    - assert (b' = edual b) as ->.
      { destruct (hd_inj b' (edual b) (hd_of b' Hb') (proj1 (hd_dual b) (hd_of b Hb))) as [?|HD']; [by rewrite Hd, <-Ey, <-Ey'|done|].
        exfalso. apply ND. by rewrite <-ech_edual, Ey'. }
      destruct (same_fuse (Cp, <[j := g1]> (<[i := e1]> M)) (Cq, <[j := g1']> (<[i := e1']> M'))) as [Hf' HsP];
        [done|done|apply mrel_insert; [apply mrel_insert; [apply Hr|done]|done]|].
      apply (tau_by _ (Cp, <[j := g1]> (<[i := e1]> M)) _ (EvSync i j (SSend b w)) h D);
        [by eapply p_act_msg|done|done|simpl; tauto|apply HC1|apply HCq|exact HsP|exact Hf'|intros _; apply senv_eqv_refl|].
      intros N Ξ0 Ξp' HN Hs0 Hg0. pose proof Hs0 as (Mw & ? & ? & ? & ? & ? & ? & ? & ? & Ξa & Ξb & Ξc &
        E1n & E2n & Hw0 & HLa & HLb & HLc & Ξn & HnQ & EΞ).
      assert (ech b ∈ Cp) as HbC by (apply sync_restr; [by eapply elem_of_dom_2 in E1n|by eapply elem_of_dom_2 in E2n]).
      assert (∀ e0, e0 ∈ Mw → e0 ∈ dom Ξb → holds Ξb i e0) as Hwb.
      { intros e0 He0 Hd0. rewrite (hlow_dom _ _ _ _ HLb), (hlow_dom _ _ _ _ HLa) in Hd0.
        destruct (Hw0 e0 He0) as [Hh0|[Hn0 _]]; [|done].
        apply (hlow_holds _ _ _ _ _ _ HLb), (hlow_holds _ _ _ _ _ _ HLa), Hh0. }
      split_and!.
      + apply senv_eqv_of_eq. simpl. rewrite EΞ. rewrite mproj_hifc_ins_restr by done.
        rewrite mproj_hifc_ins_restr by (by rewrite ech_edual).
        rewrite mproj_hifc_union_restr by (intros k Hk; by destruct (HnQ k Hk) as [? _]). apply mproj_hifc_hfst_eq.
        rewrite (hfst_hmove' _ _ _ _ _ Hwb HLc), (hfst_hlow _ _ _ _ HLb), (hfst_hlow _ _ _ _ HLa). done.
      + rewrite Ey. apply (hnext_fsend Cp Cq D h i j b w w' Ξ Ξp' (pheld Σ p)); [exact hinj|exact HPh|apply Hd|exact Hchp|exact HCpq
          |apply HDq|apply HDc|by apply notD|exists Ξ0; split; [exact Hs0|exact Hg0]].
      + apply (hdpairs_shD h D Ξ); [|exact (HzN N HN)]. rewrite EΞ.
        apply hshD_insert; [by apply notD|]. apply hshD_insert; [apply notD; by rewrite ech_edual|].
        assert (hshD h D Ξ Ξc) as H3.
        { eapply hshD_trans; [|exact (hshD_hmove _ _ _ _ _ _ _ Hwb HLc)].
          eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ HLa)|exact (hshD_hlow _ _ _ _ _ _ HLb)]. }
        intros k he' E Hk'. apply lookup_union_Some_raw in E as [E|[_ E]]; [exact (H3 k he' E Hk')|].
        exfalso. destruct (HnQ k (elem_of_dom_2 _ _ _ E)) as [A _]. by apply (notD k A).
      + intros o Hoc. by apply notD.
  Qed.

  Local Lemma fuse_ok_subC (C' : gset chan) E' : C' ⊆ Cp → fuse_ok h D Σ (C', E').
  Proof.
    intros HC'. destruct Hok as (A1 & A2 & A3 & A4 & A5). split_and!; [done| | |set_solver|done].
    - intros o1 o2 H1 H2. apply A2; unfold pheld in *; simpl in *; set_solver.
    - intros o1 o2 H1 H2. apply A3; unfold pheld in *; simpl in *; set_solver.
  Qed.

  Local Lemma gch_minus c : c ∈ Cp → set_map (gch h) (Cp ∖ {[c]}) ∪ D = Cq ∖ {[gch h c]}.
  Proof.
    intros Hc. rewrite Eq1. apply set_eq. intros x. split.
    - intros [(z & -> & Hzz)%elem_of_map|HxD]%elem_of_union.
      + apply elem_of_difference. split; [apply elem_of_union_l; apply elem_of_map_2; set_solver|].
        rewrite elem_of_singleton. intros E. assert (z ∈ Cp ∧ z ≠ c) as [Hz1 Hz2] by set_solver.
        apply Hz2. apply (hd_chan (EPos z) c); [right; right; done|done|]. by rewrite gch_ech.
      + apply elem_of_difference. split; [set_solver|]. rewrite elem_of_singleton. intros ->.
        apply (HDc (gch h c) HxD). by apply elem_of_map_2.
    - intros [Hx Nx]%elem_of_difference. rewrite elem_of_singleton in Nx.
      apply elem_of_union in Hx as [(z & -> & Hzz)%elem_of_map|HxD]; [|by apply elem_of_union_r].
      apply elem_of_union_l, elem_of_map. exists z. split; [done|]. set_solver.
  Qed.

  Local Lemma tau_close i j y e' e1' g' g1' : i ≠ j →
    M' !! i = Some e' → M' !! j = Some g' →
    tstep e' (LSess (SClose y)) e1' → tstep g' (LSess (SClose (edual y))) g1' →
    TAUq (EvSync i j (SClose y)) (Cq ∖ {[ech y]}, <[j := g1']> (<[i := e1']> M')).
  Proof.
    intros Hij Hi Hj Hse Hsg.
    destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hce).
    destruct (mrel_lookup_r R M M' j g' Hr Hj) as (g & Hg & Hcg).
    destruct (thread_back R e e' _ e1' Hce Hse) as (a & a' & Ha & Ha' & Har & Ho').
    destruct a'; simpl in Ho'; try done. subst.
    destruct a as [| | | | | |b| | | |od8]; simpl in Har; try done.
    destruct (thread_back R g g' _ g1' Hcg Hsg) as (c & c' & Hc & Hc' & Hcr & Hco').
    destruct c'; simpl in Hco'; try done. subst.
    destruct c as [| | | | | |b'| | | |od7]; simpl in Hcr; try done.
    destruct (thread_fwd R e e' (AClose b) (LSess (SClose b)) (LSess (SClose y)) e1' Hce Ha) as (e1 & Hs1 & Hc1); [done|done|done|].
    destruct (thread_fwd R g g' (AClose b') (LSess (SClose b')) (LSess (SClose (edual y))) g1' Hcg Hc) as (g1 & Hs2 & Hc2); [done|done|done|].
    pose proof (subj_held i e _ e1 b He Hs1 eq_refl) as Hb.
    pose proof (subj_held j g _ g1 b' Hg Hs2 eq_refl) as Hb'.
    assert (y = h b) as Ey by (apply Har, hd_of, Hb).
    assert (edual y = h b') as Ey' by (apply Hcr, hd_of, Hb').
    destruct (decide (ech y ∈ D)) as [HD|ND].
    - assert (ech b ∉ Cp) as Nb by (intros Hp; apply (notD b Hp); by rewrite <-Ey).
      assert (ech b' ∉ Cp) as Nb' by (intros Hp; apply (notD b' Hp); by rewrite <-Ey', ech_edual).
      assert (b ∈ dom Σ) as Hbd by (by destruct Hb).
      assert (b' ∈ dom Σ) as Hbd' by (by destruct Hb').
      destruct (self_close i j b b' e e1 e1' g g1 g1' Hij He Hg Hs1 Hs2 Hc1 Hc2 Hbd Hbd')
        as (Ξq' & Ht & HP); [by rewrite <-Ey|by rewrite <-Ey', <-Ey|].
      exists W1, Ξq'. rewrite Ey. split_and!; [apply wext_refl|exact Ht|]. apply at_cost_sync. exact HP.
    - assert (b' = edual b) as ->.
      { destruct (hd_inj b' (edual b) (hd_of b' Hb') (proj1 (hd_dual b) (hd_of b Hb))) as [?|HD']; [by rewrite Hd, <-Ey, <-Ey'|done|].
        exfalso. apply ND. by rewrite <-ech_edual, Ey'. }
      assert (ech b ∈ Cp) as Hc0.
      { destruct Hb as [|Hb]; [done|]. destruct Hb' as [Hb'|Hb']; [by rewrite ech_edual in Hb'|].
        exfalso. exact (Hpf b Hb Hb'). }
      assert (ech y = gch h (ech b)) as Ec0 by (rewrite Ey; apply gch_ech).
      assert (qfuse h D Σ (Cp ∖ {[ech b]}, <[j := g1]> (<[i := e1]> M)) (Cq ∖ {[ech y]}, <[j := g1']> (<[i := e1']> M'))) as Hf'.
      { split_and!.
        * apply fuse_ok_subC. set_solver.
        * simpl. rewrite Ec0. symmetry. by apply gch_minus.
        * apply (mrel_mono_in R); [|apply mrel_insert; [|done]; apply mrel_insert; [apply Hr|done]].
          intros e0 o o' _ _ Hoo' Ho. apply Hoo'. revert Ho. simpl. set_solver. }
      apply (tau_by _ (Cp ∖ {[ech b]}, <[j := g1]> (<[i := e1]> M)) _ (EvSync i j (SClose b)) h D);
        [by eapply p_act_close|done|done|simpl; tauto|simpl; pose proof HC1 as X; set_solver|simpl; pose proof HCq as X; set_solver
        | |exact Hf'|intros _; apply senv_eqv_refl|].
      { split_and!; [simpl; pose proof HC1 as X; set_solver|apply HT|apply Hpf]. }
      intros N Ξ0 Ξp' HN Hs0 Hg0. pose proof Hs0 as (Ξa & Ξb & H1n & H2n & HLa & HLb & EΞ).
      split_and!.
      + rewrite EΞ. apply senv_eqv_of_eq. apply mproj_hifc_eq. intros o. simpl. rewrite !lookup_hfst.
        destruct (decide (ech o = ech b)) as [Eo|Eo].
        * rewrite decide_False by set_solver. rewrite decide_True by (by rewrite Eo).
          apply ech_eq in Eo as [<-| ->]; [by rewrite lookup_delete_eq|].
          rewrite lookup_delete_ne by apply edual_ne. by rewrite edual_edual, lookup_delete_eq.
        * rewrite (decide_ext (ech o ∈ Cp ∖ {[ech b]}) (ech o ∈ Cp)) by set_solver. case_decide; [done|].
          rewrite lookup_delete_ne by (intros <-; done). rewrite lookup_delete_ne by (intros <-; rewrite ech_edual in Eo; done).
          rewrite <-!lookup_hfst. by rewrite (hfst_hlow _ _ _ _ HLb), (hfst_hlow _ _ _ _ HLa).
      + rewrite Ey. apply (hnext_fclose Cp Cq D h i j b Ξ Ξp' (pheld Σ p)); [exact hinj|exact HPh|apply Hd|exact Hchp|exact HCpq
          |apply HDc|by apply notD|exists Ξ0; split; [exact Hs0|exact Hg0]].
      + rewrite EΞ. apply (hdpairs_shD h D Ξ); [|exact (HzN N HN)].
        apply hshD_delete, hshD_delete.
        eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ HLa)|exact (hshD_hlow _ _ _ _ _ _ HLb)].
      + intros o Hoc. apply notD. simpl in Hoc. by apply elem_of_difference in Hoc as [? _].
  Qed.

  Local Lemma tau_choice i j y k e' e1' g' g1' : i ≠ j →
    M' !! i = Some e' → M' !! j = Some g' →
    tstep e' (LSess (SSel y k)) e1' → tstep g' (LSess (SBra (edual y) k)) g1' →
    TAUq (EvSync i j (SSel y k)) (Cq, <[j := g1']> (<[i := e1']> M')).
  Proof.
    intros Hij Hi Hj Hse Hsg.
    destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hce).
    destruct (mrel_lookup_r R M M' j g' Hr Hj) as (g & Hg & Hcg).
    destruct (thread_back R e e' _ e1' Hce Hse) as (a & a' & Ha & Ha' & Har & Ho').
    destruct a'; simpl in Ho'; try done. destruct Ho' as [-> ->].
    destruct a as [| | | | | | | |b k0| |od8]; simpl in Har; try done. destruct Har as [Rb ->].
    destruct (thread_back R g g' _ g1' Hcg Hsg) as (c & c' & Hc & Hc' & Hcr & Hco').
    destruct c'; simpl in Hco'; try done. subst.
    destruct c as [| | | | | | | | |b'|od7]; simpl in Hcr; try done.
    destruct (thread_fwd R e e' (ASel b k) (LSess (SSel b k)) (LSess (SSel y k)) e1' Hce Ha) as (e1 & Hs1 & Hc1); [done|done|done|].
    destruct (thread_fwd R g g' (ABra b') (LSess (SBra b' k)) (LSess (SBra (edual y) k)) g1' Hcg Hc) as (g1 & Hs2 & Hc2); [done|done|done|].
    pose proof (subj_held i e _ e1 b He Hs1 eq_refl) as Hb.
    pose proof (subj_held j g _ g1 b' Hg Hs2 eq_refl) as Hb'.
    assert (y = h b) as Ey by (apply Rb, hd_of, Hb).
    assert (edual y = h b') as Ey' by (apply Hcr, hd_of, Hb').
    destruct (decide (ech y ∈ D)) as [HD|ND].
    - assert (ech b ∉ Cp) as Nb by (intros Hp; apply (notD b Hp); by rewrite <-Ey).
      assert (ech b' ∉ Cp) as Nb' by (intros Hp; apply (notD b' Hp); by rewrite <-Ey', ech_edual).
      assert (b ∈ dom Σ) as Hbd by (by destruct Hb).
      assert (b' ∈ dom Σ) as Hbd' by (by destruct Hb').
      destruct (self_choice i j b b' k e e1 e1' g g1 g1' Hij He Hg Hs1 Hs2 Hc1 Hc2 Hbd Hbd')
        as (Ξq' & Ht & HP); [by rewrite <-Ey|by rewrite <-Ey', <-Ey|].
      exists W1, Ξq'. rewrite Ey. split_and!; [apply wext_refl|exact Ht|]. apply at_cost_sync. exact HP.
    - assert (b' = edual b) as ->.
      { destruct (hd_inj b' (edual b) (hd_of b' Hb') (proj1 (hd_dual b) (hd_of b Hb))) as [?|HD']; [by rewrite Hd, <-Ey, <-Ey'|done|].
        exfalso. apply ND. by rewrite <-ech_edual, Ey'. }
      destruct (same_fuse (Cp, <[j := g1]> (<[i := e1]> M)) (Cq, <[j := g1']> (<[i := e1']> M'))) as [Hf' HsP];
        [done|done|apply mrel_insert; [apply mrel_insert; [apply Hr|done]|done]|].
      apply (tau_by _ (Cp, <[j := g1]> (<[i := e1]> M)) _ (EvSync i j (SSel b k)) h D);
        [by eapply p_act_choice|done|done|simpl; tauto|apply HC1|apply HCq|exact HsP|exact Hf'|intros _; apply senv_eqv_refl|].
      intros N Ξ0 Ξp' HN Hs0 Hg0. pose proof Hs0 as (? & ? & ? & ? & ? & ? & ? & ? & Ξa & Ξb &
        E1n & E2n & HLa & HLb & EΞ).
      assert (ech b ∈ Cp) as HbC by (apply sync_restr; [by eapply elem_of_dom_2 in E1n|by eapply elem_of_dom_2 in E2n]).
      split_and!.
      + apply senv_eqv_of_eq. simpl. rewrite EΞ. rewrite mproj_hifc_ins_restr by done.
        rewrite mproj_hifc_ins_restr by (by rewrite ech_edual). apply mproj_hifc_hfst_eq.
        by rewrite (hfst_hlow _ _ _ _ HLb), (hfst_hlow _ _ _ _ HLa).
      + rewrite Ey. apply (hnext_fsel Cp Cq D h i j b k Ξ Ξp' (pheld Σ p)); [exact hinj|exact HPh|apply Hd|exact Hchp|exact HCpq
          |apply HDc|by apply notD|exists Ξ0; split; [exact Hs0|exact Hg0]].
      + apply (hdpairs_shD h D Ξ); [|exact (HzN N HN)]. rewrite EΞ.
        apply hshD_insert; [by apply notD|]. apply hshD_insert; [apply notD; by rewrite ech_edual|].
        eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ HLa)|exact (hshD_hlow _ _ _ _ _ _ HLb)].
      + intros o Hoc. by apply notD.
  Qed.
  Local Lemma HCq' o : ech o ∈ Cp → ech (h o) ∈ (set_map (gch h) Cp : gset chan).
  Proof. intros Ho. rewrite gch_ech. by apply elem_of_map_2. Qed.

  Local Lemma fwd_act i e : M !! i = Some e →
    ∀ a, act e = Some a → ∃ e' a', M' !! i = Some e' ∧ crel R e e' ∧ act e' = Some a' ∧ arel R a a'.
  Proof.
    intros He a Ha. destruct (mrel_lookup R M M' i e Hr He) as (e' & He' & Hc).
    destruct (crel_act R e e' Hc) as [[E _]|(a0 & a' & E & Ha' & Har)]; [congruence|].
    rewrite Ha in E. injection E as <-. eauto 10.
  Qed.

  Local Lemma fwd_tau ev pc' : istep (Cp, M) ev pc' → ev_tau ev →
    ∃ ev' qc', istep (Cq, M') ev' qc' ∧ ev_tau ev'.
  Proof.
    intros Hst Hτ. remember (Cp, M) as pc0 eqn:Epc.
    destruct Hst as [C0 M0 i α e e1 Hi Hs0 Hα|C0 M0 i e c e1 Hi Hs0 Hc0 HcE|C0 M0 i j e v e1 Hi Hs0 Hj
      |C0 M0 i j o v e e1 g g1 Hij Hi Hj He0 Hg0|C0 M0 i j o e e1 g g1 Hij Hi Hj He0 Hg0 HCo
      |C0 M0 i j o k e e1 g g1 Hij Hi Hj He0 Hg0|C0 M0 i e o1 o2 e1 Hi Hs0 HCo|C0 M0 i e σ e1 Hi Hs0 HCo
      |C0 M0 i e od e1 Hi Hs0];
      try (by unfold ev_tau in Hτ); injection Epc as -> ->.
    - destruct (act_step _ _ _ Hs0) as (a & Ha & Hoa). destruct (fwd_act i e Hi a Ha) as (e' & a' & Hi' & _ & Ha' & Har).
      destruct (act_offer e' a' α Ha') as [e1' He1']; [destruct Hα as [-> | ->]; destruct a; simpl in Hoa; try done; destruct a'; simpl in Har; done|].
      eexists _, _. split; [by eapply p_act_beta|done].
    - destruct (act_step _ _ _ Hs0) as (a & Ha & Hoa). apply offers_new in Hoa as ->.
      destruct (fwd_act i e Hi ANew Ha) as (e' & a' & Hi' & _ & Ha' & Har). destruct a'; simpl in Har; try done.
      destruct (exist_fresh (Cq ∪ echans (soup M'))) as [c' Hc'].
      destruct (act_offer e' ANew (LNew c') Ha' I) as [e1' He1'].
      eexists _, _. split; [eapply p_act_new; [done|done|set_solver|set_solver]|done].
    - destruct (act_step _ _ _ Hs0) as (a & Ha & Hoa). destruct a; simpl in Hoa; try done. subst.
      destruct (fwd_act i e Hi _ Ha) as (e' & a' & Hi' & _ & Ha' & Har). destruct a'; simpl in Har; try done.
      destruct (act_offer e' (ASpawn v0) (LSpawn v0) Ha' eq_refl) as [e1' He1'].
      eexists _, _. split; [eapply p_act_spawn; [done|done|by apply (mrel_none R M M' j Hr)]|done].
    - pose proof (subj_held i e _ e1 o Hi He0 eq_refl) as Ho.
      pose proof (subj_held j g _ g1 (edual o) Hj Hg0 eq_refl) as Ho'.
      destruct (act_step _ _ _ He0) as (a & Ha & Hoa). apply offers_send in Hoa as ->.
      destruct (act_step _ _ _ Hg0) as (c & Hc1 & Hoc). apply offers_recv in Hoc as ->.
      destruct (fwd_act i e Hi _ Ha) as (e' & a' & Hi' & _ & Ha' & Har). destruct a'; simpl in Har; try done.
      destruct (fwd_act j g Hj _ Hc1) as (g' & c' & Hj' & _ & Hc' & Hcr). destruct c'; simpl in Hcr; try done.
      destruct Har as [Ro Rv]. rename o0 into y, v0 into v'.
      assert (y = h o) as -> by (apply Ro, hd_of, Ho).
      assert (o1 = edual (h o)) as -> by (rewrite <-Hd; apply Hcr, hd_of, Ho').
      assert (is_val v') as Hv' by (eapply act_send_val; exact Ha').
      destruct (act_offer e' _ (LSess (SSend (h o) v')) Ha' (conj eq_refl eq_refl)) as [e1' He1'].
      destruct (act_offer g' _ (LSess (SRecv (edual (h o)) v')) Hc' (conj eq_refl Hv')) as [g1' Hg1'].
      eexists _, _. split; [by eapply p_act_msg|done].
    - pose proof (subj_held i e _ e1 o Hi He0 eq_refl) as Ho.
      pose proof (subj_held j g _ g1 (edual o) Hj Hg0 eq_refl) as Ho'.
      destruct (act_step _ _ _ He0) as (a & Ha & Hoa). apply offers_close in Hoa as ->.
      destruct (act_step _ _ _ Hg0) as (c & Hc1 & Hoc). apply offers_close in Hoc as ->.
      destruct (fwd_act i e Hi _ Ha) as (e' & a' & Hi' & _ & Ha' & Har). destruct a'; simpl in Har; try done.
      destruct (fwd_act j g Hj _ Hc1) as (g' & c' & Hj' & _ & Hc' & Hcr). destruct c'; simpl in Hcr; try done.
      rename o0 into y.
      assert (y = h o) as -> by (apply Har, hd_of, Ho).
      assert (o1 = edual (h o)) as -> by (rewrite <-Hd; apply Hcr, hd_of, Ho').
      destruct (act_offer e' _ (LSess (SClose (h o))) Ha' eq_refl) as [e1' He1'].
      destruct (act_offer g' _ (LSess (SClose (edual (h o)))) Hc' eq_refl) as [g1' Hg1'].
      eexists _, _. split; [by eapply p_act_close|done].
    - pose proof (subj_held i e _ e1 o Hi He0 eq_refl) as Ho.
      pose proof (subj_held j g _ g1 (edual o) Hj Hg0 eq_refl) as Ho'.
      destruct (act_step _ _ _ He0) as (a & Ha & Hoa). apply offers_sel in Hoa as ->.
      destruct (act_step _ _ _ Hg0) as (c & Hc1 & Hoc). apply offers_bra in Hoc as ->.
      destruct (fwd_act i e Hi _ Ha) as (e' & a' & Hi' & _ & Ha' & Har). destruct a'; simpl in Har; try done.
      destruct (fwd_act j g Hj _ Hc1) as (g' & c' & Hj' & _ & Hc' & Hcr). destruct c'; simpl in Hcr; try done.
      destruct Har as [Ro <-]. rename o0 into y.
      assert (y = h o) as -> by (apply Ro, hd_of, Ho).
      assert (o1 = edual (h o)) as -> by (rewrite <-Hd; apply Hcr, hd_of, Ho').
      destruct (act_offer e' _ (LSess (SSel (h o) k)) Ha' (conj eq_refl eq_refl)) as [e1' He1'].
      destruct (act_offer g' _ (LSess (SBra (edual (h o)) k)) Hc' eq_refl) as [g1' Hg1'].
      eexists _, _. split; [by eapply p_act_choice|done].
    - destruct (act_step _ _ _ Hs0) as (a & Ha & Hoa). destruct (offers_link _ _ Hoa) as (b1 & b2 & -> & Eb).
      destruct (fwd_act i e Hi _ Ha) as (e' & a' & Hi' & _ & Ha' & Har).
      destruct a' as [| | |v0|o0|o0 v0|o0|z1 z2|o0 k0|o0|od9]; simpl in Har; try done.
      destruct Har as [R1 R2].
      assert (∃ z, (z = z1 ∨ z = z2) ∧ ech z ∈ Cq) as (z & Ez & Hzq).
      { assert (o1 = b1 ∨ o1 = b2) as [<-|<-] by (assert (o1 ∈ ({[b1]} ∪ {[b2]} : gset cend)) by (rewrite <-Eb; set_solver); set_solver).
        - exists z1. split; [by left|]. rewrite (R1 (or_intror (or_intror HCo))). rewrite Eq1. apply elem_of_union_l. by apply HCq'.
        - exists z2. split; [by right|]. rewrite (R2 (or_intror (or_intror HCo))). rewrite Eq1. apply elem_of_union_l. by apply HCq'. }
      destruct (act_offer e' _ (LSess (SLink ({[z1]} ∪ {[z2]}))) Ha' eq_refl) as [e1' He1'].
      destruct Ez as [->| ->].
      + eexists _, _. split; [by eapply p_act_link|done].
      + eexists _, _. split; [eapply p_act_link; [done|by rewrite (comm_L (∪))|done]|done].
    - destruct (act_step _ _ _ Hs0) as (a & Ha & Hoa). destruct a; simpl in Hoa; try done. subst.
      destruct (fwd_act i e Hi _ Ha) as (e' & a' & Hi' & _ & Ha' & Har).
      destruct a' as [| | | | | | | | | |y]; simpl in Har; try done.
      destruct (act_offer e' _ (LDiscard y) Ha' eq_refl) as [e1' He1'].
      eexists _, _. split; [by eapply p_act_discard|done].
  Qed.

  Local Lemma eraseq : erase (Cq, M') = q.
  Proof. done. Qed.

  Local Lemma not_stable_q ev qc' : istep (Cq, M') ev qc' → ev_tau ev → ¬ stable_p q.
  Proof. intros Hst Hτ Hstb. apply (Hstb (erase qc')). exists (Cq, M'), ev, qc'. split_and!; [done|done|done|exact Hτ]. Qed.

  (** An offer of p on an end of Σ whose image is no end of D is an offer
      of q, unless q takes a τ step. *)
  Local Lemma fwd_off i σ pc' o :
    istep (Cp, M) (EvOffer i σ) pc' → o ∈ sends σ → o ∈ dom Σ → ech (h o) ∉ D →
    offered_p Σq q (h o) ∨ ¬ stable_p q.
  Proof.
    intros Hst Ho HoΣ ND'. remember (Cp, M) as pc0 eqn:Epc. remember (EvOffer i σ) as ev eqn:Eev.
    destruct Hst; try discriminate. injection Epc as -> ->. injection Eev as -> ->.
    rename e into e0, e' into e1, H into Hi, H0 into Hs0, H1 into Hsj.
    assert (ech (h o) ∉ Cq) as Nq.
    { rewrite Eq1. intros [A|A]%elem_of_union; [|done]. apply elem_of_map in A as (c & Ec & Hc0).
      apply (HC1 c Hc0). rewrite <-(hd_chan o c (or_introl HoΣ) Hc0 Ec). by apply elem_of_chans_of. }
    assert (h o ∈ dom Σq) as HoΣq by (apply elem_of_dom in HoΣ as [v Hv]; apply elem_of_dom; exists v; by apply lookupq).
    destruct (act_step _ _ _ Hs0) as (a & Ha & Hoa). destruct (fwd_act i e0 Hi a Ha) as (e' & a' & Hi' & _ & Ha' & Har).
    destruct (act_offer e' a' (alabel a') Ha' (offers_alabel a')) as [e1' He1'].
    assert (∀ σ', alabel a' = LSess σ' → h o ∈ sends σ' → subjs σ' ## Cq → offered_p Σq q (h o)) as Hoff.
    { intros σ' Ea Hos Hsj'. split; [done|]. exists σ', (erase (Cq ∖ sentc σ', <[i := e1']> M')). split; [|done].
      exists (Cq, M'), (EvOffer i σ'), (Cq ∖ sentc σ', <[i := e1']> M'). split_and!; [by apply eraseq| |done|done].
      eapply p_act_session; [done|by rewrite <-Ea|done]. }
    destruct σ as [o1 w|o1 w|o1|o1 k|o1 k|os]; simpl in Ho.
    1-5: apply elem_of_singleton in Ho as ->;
      assert (∃ y σ', R o1 y ∧ alabel a' = LSess σ' ∧ sends σ' = {[y]} ∧ subjs σ' = {[ech y]}) as (y & σ' & Ry & Ea & Es & Esj)
        by (destruct a; simpl in Hoa; try done; destruct a'; simpl in Har; try done;
            repeat (match goal with H : _ ∧ _ |- _ => destruct H end); subst; eexists _, _;
            split_and!; [eassumption|reflexivity|reflexivity|reflexivity]);
      left; rewrite (Ry (hd_of o1 (or_intror HoΣ))) in Es, Esj;
      apply (Hoff σ' Ea); [rewrite Es; set_solver|rewrite Esj; set_solver].
    destruct (offers_link _ _ Hoa) as (b1 & b2 & -> & Eb).
    destruct a' as [| | |v0|o0|o0 v0|o0|z1 z2|o0 k0|o0|od9]; simpl in Har; try done. destruct Har as [R1 R2].
    assert (o = b1 ∨ o = b2) as Ob by (rewrite Eb in Ho; set_solver).
    assert (b1 ∈ dom Σ ∨ ech b1 ∈ Cp → z1 = h b1) as E1 by (intros [?|?]; apply R1; [left|right; right]; done).
    assert (b2 ∈ dom Σ ∨ ech b2 ∈ Cp → z2 = h b2) as E2 by (intros [?|?]; apply R2; [left|right; right]; done).
    destruct (decide (ech z1 ∈ Cq)) as [Q1|Q1].
    { right. eapply (not_stable_q (EvSolo i (LSess (SLink ({[z1]} ∪ {[z2]}))) (PickLink z1 z2))); [|done].
      by eapply p_act_link. }
    destruct (decide (ech z2 ∈ Cq)) as [Q2|Q2].
    { right. eapply (not_stable_q (EvSolo i (LSess (SLink ({[z2]} ∪ {[z1]}))) (PickLink z2 z1))); [|done].
      eapply p_act_link; [done|by rewrite (comm_L (∪) {[z2]})|done]. }
    left. apply (Hoff (SLink ({[z1]} ∪ {[z2]}))); [done| |simpl; rewrite set_map_union_L, !set_map_singleton_L; set_solver].
    simpl. destruct Ob as [->| ->]; [rewrite <-E1 by (by left)|rewrite <-E2 by (by left)]; set_solver.
  Qed.

  Local Lemma offers_sends' a σ σ' : offers a (LSess σ) → offers a (LSess σ') → sends σ = sends σ'.
  Proof. destruct a, σ, σ'; simpl; intros; destruct_and?; subst; done. Qed.

  Local Lemma offered_lift o : offered_p Σ p o →
    ∃ i σ pc', istep (Cp, M) (EvOffer i σ) pc' ∧ o ∈ sends σ.
  Proof.
    intros [_ (σ & p' & Hps & Ho)]. change (pstep (erase (Cp, M)) (PSess σ) p') in Hps.
    destruct (pstep_lift _ _ _ Hps) as (ev & pc' & Hst & Hl & _). destruct ev; try discriminate.
    injection Hl as ->. eauto.
  Qed.

  Local Lemma offer_thread i σ pc' : istep (Cp, M) (EvOffer i σ) pc' →
    ∃ e e1, M !! i = Some e ∧ tstep e (LSess σ) e1.
  Proof.
    intros Hst. remember (Cp, M) as pc0 eqn:Epc. remember (EvOffer i σ) as ev eqn:Eev.
    destruct Hst; try discriminate. injection Epc as -> ->. injection Eev as -> ->. eauto.
  Qed.

  (** A link of p on an end whose image lies on a channel of q is a τ step of q. *)
  Local Lemma link_q i e e1 os o : M !! i = Some e →
    tstep e (LSess (SLink os)) e1 → o ∈ os → o ∈ dom Σ → ech (h o) ∈ Cq → ¬ stable_p q.
  Proof.
    intros Hi Hs0 Ho HoΣ Hq. destruct (act_step _ _ _ Hs0) as (a & Ha & Hoa).
    destruct (offers_link _ _ Hoa) as (b1 & b2 & -> & Eb).
    destruct (fwd_act i e Hi _ Ha) as (e' & a' & Hi' & _ & Ha' & Har).
    destruct a' as [| | |v0|o0|o0 v0|o0|z1 z2|o0 k0|o0|od9]; simpl in Har; try done. destruct Har as [R1 R2].
    destruct (act_offer e' _ (LSess (SLink ({[z1]} ∪ {[z2]}))) Ha' eq_refl) as [e1' He1'].
    assert (o = b1 ∨ o = b2) as [->| ->] by (rewrite Eb in Ho; set_solver).
    - rewrite <-(R1 (or_introl HoΣ)) in Hq. eapply (not_stable_q (EvSolo i _ (PickLink z1 z2))); [|done].
      by eapply p_act_link.
    - rewrite <-(R2 (or_introl HoΣ)) in Hq. eapply (not_stable_q (EvSolo i _ (PickLink z2 z1))); [|done].
      eapply p_act_link; [done|by rewrite (comm_L (∪) {[z2]})|done].
  Qed.

  (** Offers on the two ends of a channel of D meet in q. *)
  Local Lemma fwd_sync i j σ1 σ2 pc1 pc2 o o' :
    istep (Cp, M) (EvOffer i σ1) pc1 → istep (Cp, M) (EvOffer j σ2) pc2 →
    o ∈ sends σ1 → o' ∈ sends σ2 → o ∈ dom Σ → o' ∈ dom Σ → ech (h o) ∈ D → h o' = edual (h o) → ¬ stable_p q.
  Proof.
    intros S1 S2 Ho1 Ho2 HoΣ Ho'Σ HD Eo'.
    assert (ech (h o) ∈ Cq) as Hq by (rewrite Eq1; by apply elem_of_union_r).
    destruct (offer_thread i σ1 pc1 S1) as (e & e1 & Hi & He).
    destruct (offer_thread j σ2 pc2 S2) as (g & g1 & Hj & Hg).
    destruct (sends_ssubj _ _ Ho1) as [[os ->]|E1]; [by eapply (link_q i e e1 os o)|].
    destruct (sends_ssubj _ _ Ho2) as [[os ->]|E2].
    { eapply (link_q j g g1 os o'); try done. by rewrite Eo', ech_edual. }
    destruct (proj2 (proj2 HCs) (Cp, M) i σ1 pc1 o eq_refl S1 E1) as (S0 & x & L1 & D1).
    destruct (proj2 (proj2 HCs) (Cp, M) j σ2 pc2 o' eq_refl S2 E2) as (S0' & x' & L2 & D2).
    destruct (Hdp (h o) HD) as (T1 & z & T2 & K3 & K4 & Hs3).
    apply (kren_lookup_held h Σ o) in K3; [|apply Hk|done]. rewrite L1 in K3. injection K3 as <- <-.
    rewrite <-Eo' in K4. apply (kren_lookup_held h Σ o') in K4; [|apply Hk|done]. rewrite L2 in K4. injection K4 as <- ->.
    assert (sync σ1 σ2) as Hsy by (eapply hd_ok_sync; [exact Hs3|exact D1|exact D2|congruence|congruence]).
    assert (i ≠ j) as Hij.
    { intros ->. rewrite Hi in Hj. injection Hj as <-. destruct (act_step _ _ _ He) as (a & Ha & Hoa).
      destruct (act_step _ _ _ Hg) as (a2 & Ha2 & Hoa2). rewrite Ha in Ha2. injection Ha2 as <-.
      pose proof (offers_sends' a σ1 σ2 Hoa Hoa2) as Es.
      destruct σ1, σ2; simpl in E1, E2, Es; try discriminate; injection E1 as ->; injection E2 as ->;
        (assert (o = o') as <- by set_solver); apply (edual_ne (h o)); by rewrite <-Eo'. }
    destruct (act_step _ _ _ He) as (a & Ha & Hoa). destruct (act_step _ _ _ Hg) as (c & Hc1 & Hoc).
    destruct (fwd_act i e Hi _ Ha) as (e' & a' & Hi' & _ & Ha' & Har).
    destruct (fwd_act j g Hj _ Hc1) as (g' & c' & Hj' & _ & Hc' & Hcr).
    assert (hd o ∧ hd o') as [Hho Hho'] by (split; left; done).
    destruct σ1 as [o1 w|o1 w|o1|o1 k|o1 k|], σ2 as [o2 w2|o2 w2|o2|o2 k2|o2 k2|]; simpl in Hsy; try done;
      simpl in E1, E2; injection E1 as ->; injection E2 as ->.
    - apply offers_send in Hoa as ->. apply offers_recv in Hoc as ->.
      destruct a' as [| | |v0|o0|y v'|o0|z1 z2|o0 k0|o0|od9]; simpl in Har; try done. destruct Har as [Ry _].
      destruct c' as [| | |v0|y'|o0 v0|o0|z1 z2|o0 k0|o0|od7]; simpl in Hcr; try done.
      rewrite (Ry Hho) in Ha'. rewrite (Hcr Hho'), Eo' in Hc'.
      assert (is_val v') as Hv' by (eapply act_send_val; exact Ha').
      destruct (act_offer e' _ (LSess (SSend (h o) v')) Ha' (conj eq_refl eq_refl)) as [e1' He1'].
      destruct (act_offer g' _ (LSess (SRecv (edual (h o)) v')) Hc' (conj eq_refl Hv')) as [g1' Hg1'].
      eapply (not_stable_q (EvSync i j (SSend (h o) v'))); [|done]. by eapply p_act_msg.
    - apply offers_recv in Hoa as ->. apply offers_send in Hoc as ->.
      destruct a' as [| | |v0|y|o0 v0|o0|z1 z2|o0 k0|o0|od9]; simpl in Har; try done.
      destruct c' as [| | |v0|o0|y' v'|o0|z1 z2|o0 k0|o0|od7]; simpl in Hcr; try done. destruct Hcr as [Ry' _].
      rewrite (Har Hho) in Ha'. rewrite (Ry' Hho'), Eo' in Hc'.
      assert (is_val v') as Hv' by (eapply act_send_val; exact Hc').
      destruct (act_offer g' _ (LSess (SSend (edual (h o)) v')) Hc' (conj eq_refl eq_refl)) as [g1' Hg1'].
      destruct (act_offer e' _ (LSess (SRecv (h o) v')) Ha' (conj eq_refl Hv')) as [e1' He1'].
      eapply (not_stable_q (EvSync j i (SSend (edual (h o)) v'))); [|done].
      eapply p_act_msg; [done|done|done|done|]. by rewrite edual_edual.
    - apply offers_close in Hoa as ->. apply offers_close in Hoc as ->.
      destruct a' as [| | |v0|o0|o0 v0|y|z1 z2|o0 k0|o0|od9]; simpl in Har; try done.
      destruct c' as [| | |v0|o0|o0 v0|y'|z1 z2|o0 k0|o0|od7]; simpl in Hcr; try done.
      rewrite (Har Hho) in Ha'. rewrite (Hcr Hho'), Eo' in Hc'.
      destruct (act_offer e' _ (LSess (SClose (h o))) Ha' eq_refl) as [e1' He1'].
      destruct (act_offer g' _ (LSess (SClose (edual (h o)))) Hc' eq_refl) as [g1' Hg1'].
      eapply (not_stable_q (EvSync i j (SClose (h o)))); [|done]. by eapply p_act_close.
    - apply offers_sel in Hoa as ->. apply offers_bra in Hoc as ->.
      destruct a' as [| | |v0|o0|o0 v0|o0|z1 z2|y k'|o0|od9]; simpl in Har; try done. destruct Har as [Ry <-].
      destruct c' as [| | |v0|o0|o0 v0|o0|z1 z2|o0 k0|y'|od7]; simpl in Hcr; try done.
      rewrite (Ry Hho) in Ha'. rewrite (Hcr Hho'), Eo' in Hc'.
      destruct (act_offer e' _ (LSess (SSel (h o) k)) Ha' (conj eq_refl eq_refl)) as [e1' He1'].
      destruct (act_offer g' _ (LSess (SBra (edual (h o)) k)) Hc' eq_refl) as [g1' Hg1'].
      eapply (not_stable_q (EvSync i j (SSel (h o) k))); [|done]. by eapply p_act_choice.
    - apply offers_bra in Hoa as ->. apply offers_sel in Hoc as ->.
      destruct a' as [| | |v0|o0|o0 v0|o0|z1 z2|o0 k0|y|od9]; simpl in Har; try done.
      destruct c' as [| | |v0|o0|o0 v0|o0|z1 z2|y' k'|o0|od7]; simpl in Hcr; try done. destruct Hcr as [Ry' <-].
      rewrite (Har Hho) in Ha'. rewrite (Ry' Hho'), Eo' in Hc'.
      destruct (act_offer g' _ (LSess (SSel (edual (h o)) k2)) Hc' (conj eq_refl eq_refl)) as [g1' Hg1'].
      destruct (act_offer e' _ (LSess (SBra (h o) k2)) Ha' eq_refl) as [e1' He1'].
      eapply (not_stable_q (EvSync j i (SSel (edual (h o)) k2))); [|done].
      eapply p_act_choice; [done|done|done|done|]. by rewrite edual_edual.
  Qed.

  (** An offered end of p whose image lies on a channel of D is live
      when q is stable. *)
  Local Lemma offered_live o S0 y : stable_p q → Σ !! o = Some (S0, y) → offered_p Σ p o →
    ech (h o) ∈ D → ¬ idle S0.
  Proof.
    intros Hstq Lo Hoff HD Hid. destruct (offered_lift o Hoff) as (i & σ1 & pc1 & S1 & Ho1).
    assert (ech (h o) ∈ Cq) as Hq by (rewrite Eq1; by apply elem_of_union_r).
    destruct (offer_thread i σ1 pc1 S1) as (e & e1 & Hi & He).
    destruct (sends_ssubj _ _ Ho1) as [[os ->]|E1].
    { by apply (link_q i e e1 os o Hi He Ho1 (elem_of_dom_2 _ _ _ Lo) Hq). }
    destruct (proj2 (proj2 HCs) (Cp, M) i σ1 pc1 o eq_refl S1 E1) as (S0' & x' & L1 & D1).
    rewrite Lo in L1. injection L1 as <- <-. unfold idle in Hid. rewrite Hid in D1.
    destruct σ1; simpl in D1, E1; try discriminate;
      repeat match goal with H : ∃ _, _ |- _ => destruct H end; discriminate.
  Qed.

  Local Lemma chain :
    above_offered W1 Σ (offered_p Σ p) → stable_p q →
    ∀ y, Acc (λ a b, a ∈ pts Σ ∧ W1 ⊢ a ≺ b) y → ∀ o S0, Σ !! o = Some (S0, y) → offered_p Σ p o → ech (h o) ∈ D →
    ∃ o2 S2 y2, Σ !! o2 = Some (S2, y2) ∧ offered_p Σ p o2 ∧ ech (h o2) ∉ D ∧ W1 ⊢ y2 ≺ y.
  Proof.
    intros Hab Hstq y Hacc. induction Hacc as [y _ IH]. intros o S0 Lo Hoff HD.
    destruct (Hdp (h o) HD) as (T1 & z & T2 & K3 & K4 & Hs3).
    apply (kren_lookup_held h Σ o) in K3; [|apply Hk|by eapply elem_of_dom_2]. rewrite Lo in K3. injection K3 as <- <-.
    destruct (kren_lookup_inv _ _ _ _ K4) as (o' & Eo' & Lo').
    assert (¬ offered_p Σ p o') as Noff.
    { intros Hoff'. destruct (offered_lift o Hoff) as (i & σ1 & pc1 & S1 & Ho1).
      destruct (offered_lift o' Hoff') as (j & σ2 & pc2 & S2 & Ho2).
      apply (fwd_sync i j σ1 σ2 pc1 pc2 o o' S1 S2 Ho1 Ho2); try done;
        [by eapply elem_of_dom_2|by eapply elem_of_dom_2]. }
    assert (¬ idle T2) as Nid by (rewrite <-(idle_sdual _ _ Hs3); exact (offered_live o S0 y Hstq Lo Hoff HD)).
    destruct (Hab o' T2 y‾ Lo' Noff Nid) as (o2 & S2 & y2 & Hoff2 & Lo2 & Hlt). rewrite pt_dual_dual in Hlt.
    destruct (decide (ech (h o2) ∈ D)) as [HD2|HD2]; [|by exists o2, S2, y2].
    destruct (IH y2 (conj (pts_elem _ _ _ _ Lo2) Hlt) o2 S2 Lo2 Hoff2 HD2) as (o3 & S3 & y3 & Lo3 & Hoff3 & HD3 & Hlt3).
    exists o3, S3, y3. split_and!; [done|done|done|]. by eapply w_lt_trans.
  Qed.

  (** An offered end of p has an offered end of p below or at its point
      whose image is no end of D. *)
  Local Lemma chain' o S0 y :
    above_offered W1 Σ (offered_p Σ p) → stable_p q → Σ !! o = Some (S0, y) → offered_p Σ p o →
    ∃ o2 S2 y2, Σ !! o2 = Some (S2, y2) ∧ offered_p Σ p o2 ∧ ech (h o2) ∉ D ∧ (y2 = y ∨ W1 ⊢ y2 ≺ y).
  Proof.
    intros Hab Hstq Lo Hoff. destruct (decide (ech (h o) ∈ D)) as [HD|HD]; [|exists o, S0, y; eauto].
    destruct (chain Hab Hstq y (finite_lt_acc W1 (pts Σ) y) o S0 Lo Hoff HD) as (o2 & S2 & y2 & ?).
    exists o2, S2, y2. naive_solver.
  Qed.

  Local Lemma fwd_link i os pc' :
    istep (Cp, M) (EvOffer i (SLink os)) pc' → link_p q ∨ ¬ stable_p q.
  Proof.
    intros Hst. pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H7 & _).
    destruct (H7 _ _ _ Hst) as (o1 & o2 & S1 & S2 & x0 & fm1 & fm2 & ? & Eos & _ & L1 & L2 & _).
    destruct (offer_thread i _ pc' Hst) as (e & e1 & Hi & He).
    destruct (act_step _ _ _ He) as (a & Ha & Hoa). destruct (offers_link _ _ Hoa) as (b1 & b2 & -> & Eb).
    destruct (fwd_act i e Hi _ Ha) as (e' & a' & Hi' & _ & Ha' & Har).
    destruct a' as [| | |v0|o0|o0 v0|o0|z1 z2|o0 k0|o0|od9]; simpl in Har; try done. destruct Har as [R1 R2].
    assert (b1 ∈ dom Σ ∧ b2 ∈ dom Σ) as [Hb1 Hb2].
    { destruct (upair_cases b1 b2 o1 o2 (eq_trans (eq_sym Eb) Eos)) as [[-> ->]|[-> ->]]; split; rewrite dom_mproj; by eapply elem_of_dom_2. }
    destruct (act_offer e' _ (LSess (SLink ({[z1]} ∪ {[z2]}))) Ha' eq_refl) as [e1' He1'].
    destruct (decide (ech z1 ∈ Cq)) as [Q1|Q1].
    { right. eapply (not_stable_q (EvSolo i _ (PickLink z1 z2))); [|done]. by eapply p_act_link. }
    destruct (decide (ech z2 ∈ Cq)) as [Q2|Q2].
    { right. eapply (not_stable_q (EvSolo i _ (PickLink z2 z1))); [|done].
      eapply p_act_link; [done|by rewrite (comm_L (∪) {[z2]})|done]. }
    left. exists ({[z1]} ∪ {[z2]}), (erase (Cq ∖ ∅, <[i := e1']> M')).
    exists (Cq, M'), (EvOffer i (SLink ({[z1]} ∪ {[z2]}))), (Cq ∖ ∅, <[i := e1']> M').
    split_and!; [by apply eraseq| |done|done]. eapply p_act_session; [done|done|].
    simpl. rewrite set_map_union_L, !set_map_singleton_L. set_solver.
  Qed.

  Local Lemma stable_pq : stable_p q → stable_p p.
  Proof.
    intros Hstq p' Hps. unfold preduction in Hps. 
    change p with (erase (Cp, M)) in Hps. destruct (pstep_lift _ _ _ Hps) as (ev & pc' & Hst & Hl & _).
    destruct (fwd_tau ev pc' Hst Hl) as (ev' & qc' & Hst' & Hτ').
    by apply (not_stable_q ev' qc' Hst' Hτ').
  Qed.

  Local Lemma crel_noends e e' : crel R e e' → fends e = ∅ → e' = e.
  Proof.
    intros Hc He. rewrite (crel_emap_eq e e' Hc) by (intros o Ho; set_solver).
    rewrite <-(emap_id e) at 2. apply emap_ext_on. intros o Ho. set_solver.
  Qed.

  (** When p stops, so does q, and they agree. *)

  Local Lemma tau_clause ev q' : istep (Cq, M') ev q' → ev_tau ev → ¬ ev_dis ev → q'.1 ## chans_of Σq → TAUq ev q'.
  Proof.
    intros Hst Hτ Hnd Hpre. remember (Cq, M') as qc eqn:Eqc.
    destruct Hst as [C0 M0 i α e e' Hi Hs0 Hα|C0 M0 i e c e' Hi Hs0 Hc HcE|C0 M0 i j e v e' Hi Hs0 Hj
      |C0 M0 i j o v e e' f f' Hij Hi Hj He Hf0|C0 M0 i j o e e' f f' Hij Hi Hj He Hf0
      |C0 M0 i j o b e e' f f' Hij Hi Hj He Hf0|C0 M0 i e o1 o2 e' Hi Hs0 HCC0|C0 M0 i e σ e' Hi Hs0 HCC0
      |C0 M0 i e od e' Hi Hs0];
      try (by unfold ev_tau in Hτ); try (exfalso; apply Hnd; exact I); injection Eqc as -> ->.
    - by eapply tau_beta.
    - by eapply tau_new.
    - by eapply tau_spawn.
    - by eapply tau_msg.
    - by eapply tau_close.
    - by eapply tau_choice.
    - by eapply tau_link.
  Qed.

  (** The receives of q. *)
  Local Lemma off_recv i y w' e' e1' : M' !! i = Some e' →
    tstep e' (LSess (SRecv y w')) e1' → ech y ∉ Cq →
    mq_recv κ cm n (Vm κ cm) (Pm κ cm) W1 Ξq T (Cq, M') i y w' (Cq ∖ ∅, <[i := e1']> M').
  Proof.
    intros Hi Hs' Ny. destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hc).
    destruct (thread_back R e e' _ e1' Hc Hs') as (a & a' & Ha & Ha' & Har & Ho').
    destruct a'; simpl in Ho'; try done. destruct Ho' as [-> Hw'].
    destruct a as [| | | |b| | | | | |od8]; simpl in Har; try done.
    destruct (act_offer e (ARecv b) (LSess (SRecv b w')) Ha (conj eq_refl Hw')) as [f0 Hf0].
    destruct (subj_iface i e _ f0 b y He Hf0 eq_refl Har Ny) as (Hb & -> & Nb & ND).
    assert (∀ w0 f, tstep e (LSess (SRecv b w0)) f →
      istep (Cp, M) (EvOffer i (SRecv b w0)) (Cp ∖ ∅, <[i := f]> M)) as Hst.
    { intros w0 f Hff. eapply p_act_session; [done|exact Hff|]. simpl. intros c A B. apply elem_of_singleton in A as ->. done. }
    pose proof HC as (_ & _ & _ & _ & _ & H3 & _).
    destruct (H3 _ _ _ _ (Hst _ _ Hf0)) as (S0 & x & fm & m & U & S & LbΨ & U0 & HX7 & _).
    assert (b ∈ dom Ξ) as HbΞ by (pose proof LbΨ as A; apply lookup_hifc_Some in A as [_ [t A]]; by eapply elem_of_dom_2).
    assert (cnt cm (λ _, ∃ Ξ1, hlow i {[h b]} Ξq Ξ1)) as HX7q.
    { revert HX7. apply cnt_map. intros _ (Ξ1 & HL1). exists (hforget D (gren h Ξ1)). apply hlow_hforget.
      replace ({[h b]} : gset cend) with (set_map h ({[b]} : gset cend) : gset cend) by (by rewrite set_map_singleton_L).
      apply hlow_gren; [apply HkΞ| |exact HL1]. intros u Hu. by apply elem_of_singleton in Hu as ->. }
    assert (Σ !! b = Some (S0, x)) as Lb by (apply lookup_mproj_Some; eauto).
    exists S0, x, fm, m, U, S. split_and!; [simpl; rewrite EΨq0; by apply lookupΨq|done|exact HX7q|].
    intros j Ψin Ξq' Kr Hj HdjΨ [-> HokQm] HEq' Hcntq HVq. simpl in HdjΨ, HokQm, HEq'.
    pose proof EΨq as HEq. pose proof HkΨ as HkΨ0.
    pose proof Ψq_sub as HΨq.
    set (Θ2' := mproj Ψin).
    assert (set_map ech (dom Θ2') ## Cq ∖ ∅) as Hdj by (unfold Θ2'; rewrite dom_mproj; pose proof HdjΨ as X; set_solver).
    assert (ifc_matches (<[h b := (S, x⁺)]> Σq) Θ2') as HokQ.
    { rewrite EΣq0 in HokQm. exact HokQm. }
    set (Σ' := <[b := (S, x⁺)]> Σ). set (Σq' := <[h b := (S, x⁺)]> Σq).
    assert (Σq' = sdrop D (kren h Σ')) as EΣq' by (unfold Σq', Σ'; by rewrite kren_sdrop_insert).
    set (X := Cp ∪ chans_of Σ ∪ echans (soup M) ∪ Cq).
    assert (kren h Σ ##ₘ Θ2') as Hd2.
    { apply map_disjoint_spec. intros o' v1 v2 A B. destruct (kren_lookup_inv _ _ _ _ A) as (u & -> & Au).
      destruct (decide (ech (h u) ∈ D)) as [HD'|HD'].
      - apply (Hdj (ech (h u))); [apply elem_of_map; exists (h u); split; [done|by eapply elem_of_dom_2]|].
        rewrite ?difference_empty_L, Eq1. by apply elem_of_union_r.
      - apply (proj1 HokQ (h u)); [by eapply elem_of_dom_2|]. unfold Σq'. rewrite dom_insert_L.
        apply elem_of_union_r. apply elem_of_dom. eexists. by apply lookupq. }
    assert (mren h Ψ ##ₘ Ψin) as Hd2m by (apply mdisj; by rewrite mproj_mren).
    destruct (mpull_full κ cm j W1 (payload_at m U x) h Ψ Ψin w' X)
      as (h' & w0 & Ψ0 & HV0 & HdΨ0 & Ew0 & Hext & Hk'Ψ & Hrenm & Hd' & HfrΨ & HclΨ & HfrW); [done| |done|done|].
    { intros c (o & -> & Ho)%elem_of_map. unfold X. apply elem_of_union_l, elem_of_union_l, elem_of_union_r.
      apply elem_of_chans_of. by rewrite dom_mproj. }
    set (Θ0 := mproj Ψ0).
    assert (Σ ##ₘ Θ0) as HdΣ0 by (by apply mdisj).
    assert (kinj h' (Σ ∪ Θ0)) as Hk' by (unfold Θ0; rewrite <-mproj_union; by apply kinj_mproj_iff).
    assert (kren h' (Σ ∪ Θ0) = kren h Σ ∪ Θ2') as Hren.
    { unfold Θ0, Θ2'. rewrite <-mproj_union, <-mproj_mren, Hrenm, mproj_union, mproj_mren; [done|done|done]. }
    assert (∀ o, o ∈ dom Θ0 → ech o ∉ X) as Hfr by (intros o; unfold Θ0; rewrite dom_mproj; apply HfrΨ).
    assert (∀ o, o ∈ dom Θ0 → edual (h' o) ∈ dom Θ2' → edual o ∈ dom Θ0) as Hcl.
    { intros o; unfold Θ0, Θ2'; rewrite !dom_mproj; apply HclΨ. }
    assert (∀ o, o ∈ dom Θ0 → ech o ∉ Cp ∧ ech o ∉ chans_of Σ ∧ ech o ∉ echans (soup M) ∧ ech o ∉ Cq) as Fr.
    { intros o Ho. pose proof (Hfr o Ho) as N. unfold X in N. set_solver. }
    (* the step of p receiving w0 *)
    set (Rs := λ o o', (o ∈ dom Σ ∨ edual o ∈ dom Σ ∨ ech o ∈ Cp → o' = h o) ∧ (o ∈ dom Θ0 ∨ edual o ∈ dom Θ0 → o' = h' o)).
    assert (crel Rs e e') as Hcs.
    { apply (crel_mono R); [|done]. intros o o' Ho Hoo'. split; [done|]. intros Ho0.
      exfalso. assert (∃ o0, o0 ∈ dom Θ0 ∧ ech o0 = ech o) as (o0 & Ho0' & E0).
      { destruct Ho0 as [?|?]; [by exists o|exists (edual o); by rewrite ech_edual]. }
      apply (proj1 (proj2 (proj2 (Fr o0 Ho0')))). apply elem_of_echans. exists e.
      split; [apply elem_of_soup; eauto|]. apply elem_of_fchans. rewrite E0. eauto. }
    assert (crel Rs w0 w') as Hcw.
    { rewrite <-Ew0. apply crel_emap. intros o Ho. split; [|by intros _].
      assert (ech o ∉ Cp ∧ ech o ∉ chans_of Σ) as [F1 F2] by (pose proof (HfrW o Ho) as N; unfold X in N; set_solver).
      intros Hh. exfalso. destruct Hh as [A|[A|A]].
      - apply F2. by apply elem_of_chans_of.
      - apply F2. rewrite <-ech_edual. by apply elem_of_chans_of.
      - done. }
    destruct (thread_fwd Rs e e' (ARecv b) (LSess (SRecv b w0)) (LSess (SRecv (h b) w')) e1' Hcs Ha) as (f & Hff & Hcf);
      [split; [done|by eapply Vm_val]|done|done|].
    destruct (H3 _ _ _ _ (Hst _ _ Hff)) as (S0' & x' & fm'' & m' & U' & S'' & Lb' & U0' & ARX & AR).
    rewrite LbΨ in Lb'. injection Lb' as <- <- <-. rewrite U0 in U0'. injection U0' as <- <- <-.
    (* the pulled back environment *)
    assert (∀ o, o ∈ dom Σ → h' o = h o) as HhΣ.
    { intros o Ho. apply Hext. unfold X. apply elem_of_union_l, elem_of_union_l, elem_of_union_r. by apply elem_of_chans_of. }
    assert (∀ o v, Θ0 !! o = Some v → Θ2' !! h' o = Some v) as L02.
    { intros o v Hv. assert (kren h' (Σ ∪ Θ0) !! h' o = Some v) as A.
      { apply kren_lookup; [done|]. by apply lookup_union_Some_r. }
      rewrite Hren in A. apply lookup_union_Some_raw in A as [A|[_ A]]; [|done]. exfalso.
      destruct (kren_lookup_inv _ _ _ _ A) as (u & Eu & Au). rewrite <-HhΣ in Eu by (by eapply elem_of_dom_2).
      assert (o = u) as -> by (apply (Hk' o u v v); [by apply lookup_union_Some_r|by apply lookup_union_Some_l|done]).
      exact (proj1 (map_disjoint_spec Σ Θ0) HdΣ0 u _ _ Au Hv). }
    assert (∀ y2 v, Θ2' !! y2 = Some v → ∃ o, y2 = h' o ∧ Θ0 !! o = Some v) as L20.
    { intros y2 v Hv. assert ((kren h Σ ∪ Θ2') !! y2 = Some v) as A by (apply lookup_union_Some_r; done).
      rewrite <-Hren in A. destruct (kren_lookup_inv _ _ _ _ A) as (o & -> & Ao).
      apply lookup_union_Some_raw in Ao as [Ao|[_ Ao]]; [|eauto]. exfalso.
      rewrite HhΣ in Hv by (by eapply elem_of_dom_2).
      apply (proj1 (map_disjoint_spec (kren h Σ) Θ2') Hd2 (h o) v v); [apply kren_lookup; [apply Hk|done]|exact Hv]. }
    assert (dcomm h') as Hdh' by (apply Hd'; apply Hd).
    assert (∀ y2, y2 ∈ dom Θ2' → ech y2 ∉ Cq) as Nq2.
    { intros y2 Hy2 Hq. apply (Hdj (ech y2)); [by apply elem_of_map_2|]. by rewrite ?difference_empty_L. }
    assert (∀ y2, y2 ∈ dom Θ2' → y2 ∉ dom Σq') as NΣq2 by (intros y2 Hy2; by apply (proj1 HokQ)).
    assert (dom Σ' = dom Σ) as DΣ'.
    { unfold Σ'. rewrite dom_insert_L. apply set_eq. intros o. rewrite elem_of_union, elem_of_singleton. naive_solver. }
    assert (∀ o, o ∈ dom Θ0 → o ∉ dom Σ ∧ edual o ∉ dom Σ) as FΣ.
    { intros o Ho. destruct (Fr o Ho) as (_ & F2 & _). split; intros A; apply F2; [|rewrite <-ech_edual]; by apply elem_of_chans_of. }
    assert (∀ o v, Θ0 !! o = Some v → Θ2' !! h' o = Some v) as L02' by done.
    assert (∀ o, o ∈ dom Θ0 → h' o ∈ dom Θ2') as D02 by (intros o [v Hv]%elem_of_dom; eapply elem_of_dom_2, L02; eauto).
    (* matches on the side of p *)
    assert (ifc_matches Σ' Θ0) as Hok0.
    { split.
      - intros o Ho. rewrite DΣ'. by apply FΣ.
      - intros o S1 y1 S1' y1' Q1 Q2. assert (o ∈ dom Θ0) as Ho by (by eapply elem_of_dom_2).
        apply lookup_union_Some_raw in Q2 as [Q2|[_ Q2]].
        { exfalso. apply (proj2 (FΣ o Ho)). rewrite <-DΣ'. by eapply elem_of_dom_2. }
        apply (proj2 HokQ (h' o) S1 y1 S1' y1'); [by apply L02|].
        apply lookup_union_Some_raw. right. split.
        + apply not_elem_of_dom. intros A. apply (NΣq2 (edual (h' o))); [|done].
          rewrite <-Hdh'. apply D02. by eapply elem_of_dom_2.
        + rewrite <-Hdh'. by apply L02. }
    assert (set_map ech (dom Θ0) ## Cp) as Hdj0 by (intros c (o & -> & Ho)%elem_of_map; by apply Fr).
    assert (∀ o en, Ψ0 !! o = Some en → Ψin !! h' o = Some en) as L02m.
    { intros o en Hen. assert (mren h' (Ψ ∪ Ψ0) !! h' o = Some en) as A.
      { apply gren_lookup; [done|]. by apply lookup_union_Some_r. }
      rewrite Hrenm in A. apply lookup_union_Some_raw in A as [A|[_ A]]; [|done]. exfalso.
      destruct (gren_lookup_inv _ _ _ _ A) as (u & Eu & Au).
      rewrite <-HhΣ in Eu by (rewrite dom_mproj; by eapply elem_of_dom_2).
      assert (o = u) as -> by (apply (Hk'Ψ o u en en); [by apply lookup_union_Some_r|by apply lookup_union_Some_l|done]).
      exact (proj1 (map_disjoint_spec Ψ Ψ0) HdΨ0 u _ _ Au Hen). }
    assert (set_map ech (dom Ψ0) ## Cp) as Hdj0' by (unfold Θ0 in Hdj0; by rewrite <-dom_mproj).
    assert (ifc_matches (mproj (<[b := ((S, x⁺), (fm.2.1, fm.2))]> Ψ)) (mproj Ψ0)) as Hok0' by (rewrite mproj_insert; exact Hok0).
    assert (b ∈ dom Ψ) as HbΨ by (by eapply elem_of_dom_2).
    (* the new channels of D *)
    set (RB := set_map (λ o, ech (h' o)) (filter (λ o, edual (h' o) ∈ dom Σq') (dom Θ0)) : gset chan).
    assert (∀ c, c ∈ RB ↔ ∃ o, o ∈ dom Θ0 ∧ ech (h' o) = c ∧ edual (h' o) ∈ dom Σq') as LRB.
    { intros c. unfold RB. rewrite elem_of_map. setoid_rewrite elem_of_filter. naive_solver. }
    set (D' := D ∪ RB).
    set (Σ2 := recv_env Σ' Θ0). set (C2 := (Cp ∖ ∅) ∪ ifc_closed Σ' Θ0).
    assert (∀ u, u ∈ dom Σ → edual u ∉ dom Θ0) as NΣ0.
    { intros u Hu A. apply (proj2 (FΣ (edual u) A)). by rewrite edual_edual. }
    assert (∀ u v, Σ2 !! u = Some v ↔ Σ' !! u = Some v ∨ (Θ0 !! u = Some v ∧ edual u ∉ dom Θ0)) as LΣ2.
    { intros u v. unfold Σ2. rewrite (recv_env_lookup' _ _ _ _ Hok0). split.
      - intros [[A _]|[A [_ B]]]; [by left|by right].
      - intros [A|[A B]].
        + left. split; [done|]. apply NΣ0. rewrite <-DΣ'. by eapply elem_of_dom_2.
        + right. split_and!; [done| |done]. rewrite DΣ'. by apply FΣ; eapply elem_of_dom_2. }
    assert (∀ u, u ∈ dom Σ2 → u ∈ dom Σ ∨ u ∈ dom Θ0) as DΣ2.
    { intros u [v Hv]%elem_of_dom. apply LΣ2 in Hv as [A|[A _]]; [left; rewrite <-DΣ'|right]; by eapply elem_of_dom_2. }
    assert (∀ c, c ∈ ifc_closed Σ' Θ0 ↔ ∃ o, o ∈ dom Θ0 ∧ ech o = c ∧ edual o ∈ dom Θ0) as LRb.
    { intros c. rewrite closed_elem'. split; [|naive_solver]. intros (o & A & B & [C|C]); [|eauto].
      exfalso. apply (proj2 (FΣ o A)). by rewrite <-DΣ'. }
    assert (∀ u, pheld Σ2 (C2, ∅) u → pheld Σ p u ∨ u ∈ dom Θ0) as Hph2.
    { intros u [Hu|Hu]; [destruct (DΣ2 u Hu); [left; by left|by right]|]. unfold C2 in Hu.
      simpl in Hu. rewrite ?difference_empty_L in Hu. apply elem_of_union in Hu as [Hu|Hu]; [left; by right|right].
      apply LRb in Hu as (o & Ho & Eo & Ho'). apply ech_eq in Eo as [<-| ->]; [done|done]. }
    assert (∀ u, pheld Σ p u → h' u = h u) as Hhp.
    { intros u [Hu|Hu]; apply Hext; unfold X; [apply elem_of_union_l, elem_of_union_l, elem_of_union_r; by apply elem_of_chans_of|set_solver]. }
    assert (∀ u, u ∈ dom Θ0 → ech (h' u) ∉ Cq) as N0q by (intros u Hu; apply Nq2, D02, Hu).
    assert (∀ u, pheld Σ p u → u ∈ dom Θ0 → False) as Np0.
    { intros u [Hu|Hu] Hu0; [by apply (proj1 (FΣ u Hu0))|by apply (proj1 (Fr u Hu0))]. }
    assert (∀ u o, pheld Σ p u → o ∈ dom Θ0 → ech (h u) = ech (h' o) → u ∈ dom Σ ∧ ech (h u) ∉ D ∧ h u ∈ dom Σq) as Hcross.
    { intros u o Hu Ho E. destruct Hu as [Hu|Hu].
      - assert (ech (h u) ∉ D) as ND'.
        { intros HDu. apply (N0q o Ho). rewrite <-E, Eq1. by apply elem_of_union_r. }
        split_and!; [done|done|]. apply elem_of_dom in Hu as [v Hv]. apply elem_of_dom. exists v. by apply lookupq.
      - exfalso. apply (N0q o Ho). rewrite <-E, Eq1, gch_ech. apply elem_of_union_l. by apply elem_of_map_2. }
    assert (dom Σq ⊆ dom Σq') as DΣq by (unfold Σq'; rewrite dom_insert_L; set_solver).
    assert (fuse_ok h' D' Σ2 (C2, ∅)) as Hok2.
    { destruct Hok as (A1 & A2 & A3 & A4 & A5). split_and!.
      - done.
      - intros u1 u2 B1 B2 E. destruct (Hph2 u1 B1) as [P1|P1], (Hph2 u2 B2) as [P2'|P2'].
        + rewrite !Hhp in E by done. by apply A2.
        + exfalso. rewrite Hhp in E by done. apply (N0q u2 P2'). rewrite <-E.
          destruct (decide (u1 ∈ dom Σ)) as [Hu1|Hu1].
          * exfalso. apply elem_of_dom in Hu1 as [v Hv]. apply elem_of_dom in P2' as [v' Hv'].
            apply (proj1 (map_disjoint_spec (kren h Σ) Θ2') Hd2 (h u1) v v'); [apply kren_lookup; [apply Hk|done]|by rewrite E; apply L02].
          * destruct P1 as [?|P1]; [done|]. rewrite Eq1, gch_ech. apply elem_of_union_l. by apply elem_of_map_2.
        + exfalso. rewrite (Hhp u2) in E by done. apply (N0q u1 P1). rewrite E.
          destruct (decide (u2 ∈ dom Σ)) as [Hu2|Hu2].
          * exfalso. apply elem_of_dom in Hu2 as [v Hv]. apply elem_of_dom in P1 as [v' Hv'].
            apply (proj1 (map_disjoint_spec (kren h Σ) Θ2') Hd2 (h u2) v v'); [apply kren_lookup; [apply Hk|done]|by rewrite <-E; apply L02].
          * destruct P2' as [?|P2']; [done|]. rewrite Eq1, gch_ech. apply elem_of_union_l. by apply elem_of_map_2.
        + apply elem_of_dom in P1 as [v1 V1]. apply elem_of_dom in P2' as [v2 V2].
          apply (Hk' u1 u2 v1 v2); [by apply lookup_union_Some_r|by apply lookup_union_Some_r|done].
      - intros u1 u2 B1 B2 E. destruct (Hph2 u1 B1) as [P1|P1], (Hph2 u2 B2) as [P2'|P2'].
        + rewrite !Hhp in E by done. destruct (A3 u1 u2 P1 P2' E) as [?|?]; [by left|right; rewrite (Hhp u1) by done; by apply elem_of_union_l].
        + right. rewrite (Hhp u1) in E |- * by done. destruct (Hcross u1 u2 P1 P2') as (Hu1 & _ & Hq1); [by rewrite E, ech_edual|].
          apply elem_of_union_r, LRB. exists u2. split_and!; [done|by rewrite E, ech_edual|rewrite E, edual_edual; by apply DΣq].
        + right. rewrite (Hhp u2) in E by done. destruct (Hcross u2 u1 P2' P1) as (Hu2 & _ & Hq2); [by rewrite E, ech_edual|].
          apply elem_of_union_r, LRB. exists u1. split_and!; [done|done|rewrite <-E; by apply DΣq].
        + left. assert (edual u1 ∈ dom Θ0) as Hd1.
          { apply Hcl; [done|]. rewrite <-E. by apply D02. }
          apply elem_of_dom in P2' as [v2 V2]. apply elem_of_dom in Hd1 as [v1 V1].
          apply (Hk' u2 (edual u1) v2 v1); [by apply lookup_union_Some_r|by apply lookup_union_Some_r|by rewrite Hdh'].
      - intros c Hc1 Hc2. simpl in Hc2. apply elem_of_map in Hc2 as (u & -> & Hu).
        unfold C2 in Hu. rewrite ?difference_empty_L in Hu. apply elem_of_union in Hu as [Hu|Hu].
        + assert (gch h' u = gch h u) as Eg by (unfold gch; rewrite Hhp; [done|by right]).
          rewrite Eg in Hc1. apply elem_of_union in Hc1 as [Hc1|Hc1]; [apply (A4 _ Hc1); by apply elem_of_map_2|].
          apply LRB in Hc1 as (o & Ho & Eo & _). apply (N0q o Ho). rewrite Eo, Eq1. apply elem_of_union_l. by apply elem_of_map_2.
        + apply LRb in Hu as (o & Ho & <- & Ho'). unfold gch in Hc1.
          assert (ech (h' (EPos (ech o))) = ech (h' o)) as Eo.
          { destruct o as [c0|c0]; simpl; [done|]. change (ENeg c0) with (edual (EPos c0)). by rewrite Hdh', ech_edual. }
          rewrite Eo in Hc1. apply elem_of_union in Hc1 as [Hc1|Hc1].
          * apply (N0q o Ho). rewrite Eq1. by apply elem_of_union_r.
          * apply LRB in Hc1 as (o2 & Ho2 & E2 & Hq2). symmetry in E2. apply ech_eq in E2 as [E2|E2].
            -- apply (NΣq2 (edual (h' o2))); [|done]. rewrite E2, <-Hdh'. by apply D02.
            -- apply (NΣq2 (edual (h' o2))); [|done]. rewrite E2, edual_edual. by apply D02.
      - intros o' Ho'. assert (kinj h' Σ2) as K2.
        { apply (kinj_sub h' (Σ ∪ Θ0)); [|done]. intros u Hu. rewrite dom_union_L, elem_of_union. by apply DΣ2. }
        apply elem_of_union in Ho' as [HoD|HoRB].
        + destruct (A5 o' HoD) as (T1 & z & T2 & K3 & K4 & Hs3). exists T1, z, T2.
          assert (∀ o'' v, kren h Σ !! o'' = Some v → ech o'' ∈ D → kren h' Σ2 !! o'' = Some v) as Hmv.
          { intros o'' v A HD'. destruct (kren_lookup_inv _ _ _ _ A) as (u & -> & Au).
            assert (u ≠ b) as Nub by (intros ->; done).
            rewrite <-(Hhp u) by (left; by eapply elem_of_dom_2). apply kren_lookup; [done|]. apply LΣ2. left.
            unfold Σ'. by rewrite lookup_insert_ne. }
          split_and!; [by apply Hmv|apply Hmv; [done|by rewrite ech_edual]|done].
        + apply LRB in HoRB as (o & Ho & Eo & Hq). apply elem_of_dom in Hq as [[S1' y1'] Hq]. pose proof Hq as Hq0.
          rewrite EΣq' in Hq. apply sdrop_lookup in Hq as [Hq NDq]. destruct (kren_lookup_inv _ _ _ _ Hq) as (u & Eu & Lu).
          apply elem_of_dom in Ho as [[S1 y1] Lo] .
          destruct (proj2 HokQ (h' o) S1 y1 S1' y1') as [Ey Hsy]; [by apply L02| |].
          { by apply lookup_union_Some_l. }
          subst y1'.
          assert (u ∈ dom Σ) as Hu by (rewrite <-DΣ'; by eapply elem_of_dom_2).
          assert (Σ2 !! u = Some (S1', y1‾)) as LuΣ2 by (apply LΣ2; by left).
          assert (Σ2 !! o = Some (S1, y1)) as LoΣ2.
          { apply LΣ2. right. split; [done|]. intros A. apply (NΣq2 (edual (h' o))).
            - rewrite <-Hdh'. by apply D02.
            - by eapply elem_of_dom_2. }
          assert (h' u = edual (h' o)) as Ehu by (rewrite Hhp by (by left); by rewrite Eu).
          apply ech_eq in Eo as [-> | ->].
          * exists S1, y1, S1'. split_and!; [by apply kren_lookup|rewrite <-Ehu; by apply kren_lookup|done].
          * exists S1', y1‾, S1. rewrite edual_edual, pt_dual_dual. split_and!; [rewrite <-Ehu; by apply kren_lookup|by apply kren_lookup|by apply sdual_sym]. }
    assert (kinj h' Σ2) as K2.
    { apply (kinj_sub h' (Σ ∪ Θ0)); [|done]. intros u Hu. rewrite dom_union_L, elem_of_union. by apply DΣ2. }
    assert (∀ u, u ∈ dom Σ2 → u ∈ dom Σ ∨ (u ∈ dom Θ0 ∧ edual u ∉ dom Θ0)) as DΣ2'.
    { intros u [v Hv]%elem_of_dom. apply LΣ2 in Hv as [A|[A B]]; [left; rewrite <-DΣ'|right; split]; [by eapply elem_of_dom_2..|done]. }
    assert (∀ u, (u ∈ dom Σ ∨ edual u ∈ dom Σ ∨ ech u ∈ Cp) → h' u = h u) as Hhd.
    { intros u [Hu|[Hu|Hu]]; [apply Hhp; by left| |apply Hhp; by right].
      apply edual_inj. rewrite <-!Hdh', <-Hd. apply Hhp. by left. }
    assert (∀ u, u ∈ dom Σ2 ∨ edual u ∈ dom Σ2 ∨ ech u ∈ C2 →
      (u ∈ dom Σ ∨ edual u ∈ dom Σ ∨ ech u ∈ Cp) ∨ (u ∈ dom Θ0 ∨ edual u ∈ dom Θ0)) as Hhd2.
    { intros u [Hu|[Hu|Hu]].
      - destruct (DΣ2' u Hu) as [?|[? _]]; [left; by left|right; by left].
      - destruct (DΣ2' _ Hu) as [?|[? _]]; [left; right; by left|right; by right].
      - unfold C2 in Hu. rewrite ?difference_empty_L in Hu. apply elem_of_union in Hu as [Hu|Hu]; [left; right; by right|].
        apply LRb in Hu as (o & Ho & Eo & Ho'). right. apply ech_eq in Eo as [<-| ->]; [by left|by left]. }
    assert (C2 ## chans_of Σ2) as HC2.
    { intros c Zc Zc'. apply chans_of_elem in Zc' as (u & Hu & <-). unfold C2 in Zc.
        rewrite ?difference_empty_L in Zc. destruct (DΣ2' u Hu) as [Hu'|[Hu' Nu]].
        * apply elem_of_union in Zc as [Zc|Zc].
          -- apply (HC1 (ech u) Zc). by apply elem_of_chans_of.
          -- apply LRb in Zc as (o & Ho & Eo & _). apply (proj1 (proj2 (Fr o Ho))). rewrite Eo. by apply elem_of_chans_of.
        * apply elem_of_union in Zc as [Zc|Zc]; [by apply (proj1 (Fr u Hu'))|].
          apply LRb in Zc as (o & Ho & Eo & Ho'). apply ech_eq in Eo as [<-| ->]; [done|by rewrite edual_edual in Nu]. }
    assert (kinj h Σ') as KΣ' by (apply (kinj_sub h Σ); [by rewrite DΣ'|apply Hk]).
    assert (∀ o', o' ∈ dom Σq' → o' ∈ dom Θ2' → False) as NQ by (intros o' A B; by apply (NΣq2 o')).
    assert (sdrop D' (kren h' Σ2) = recv_env Σq' Θ2') as ES2.
    {       apply map_eq. intros o'. apply option_eq. intros v. rewrite sdrop_lookup, (recv_env_lookup' Σq' Θ2' o' v HokQ).
      unfold D'. rewrite elem_of_union. split.
      + intros [L N]. apply Decidable.not_or in N as [N1 N2].
        destruct (kren_lookup_inv _ _ _ _ L) as (u & -> & Lu). apply LΣ2 in Lu as [Lu|[Lu Nu]].
        * assert (u ∈ dom Σ) as Hu by (rewrite <-DΣ'; by eapply elem_of_dom_2).
          rewrite Hhp by (by left). rewrite Hhp in N1, N2 by (by left). left. split.
          -- rewrite EΣq'. apply sdrop_lookup. split; [by apply kren_lookup|done].
          -- intros A. apply elem_of_dom in A as [v' A]. destruct (L20 _ _ A) as (o & Eo & Ao). apply N2. apply LRB.
             exists o. split_and!; [by eapply elem_of_dom_2|by rewrite <-Eo, ech_edual|].
             rewrite <-Eo, edual_edual. apply elem_of_dom. exists v. rewrite EΣq'. apply sdrop_lookup. split; [by apply kren_lookup|done].
        * right. split_and!.
          -- by apply L02.
          -- intros A. apply N2. apply LRB. exists u. split_and!; [by eapply elem_of_dom_2|done|done].
          -- intros A. apply Nu. apply Hcl; [by eapply elem_of_dom_2|done].
      + intros [[L N]|[L [N1 N2]]].
        * pose proof L as L'. rewrite EΣq' in L'. apply sdrop_lookup in L' as [L' ND'].
          destruct (kren_lookup_inv _ _ _ _ L') as (u & -> & Lu).
          assert (u ∈ dom Σ) as Hu by (rewrite <-DΣ'; by eapply elem_of_dom_2).
          split.
          -- rewrite <-(Hhp u) by (by left). apply kren_lookup; [done|]. apply LΣ2. by left.
          -- intros [HD'|HRB]; [done|]. apply LRB in HRB as (o & Ho & Eo & Hq). symmetry in Eo. apply ech_eq in Eo as [Eo|Eo].
             ++ apply (NQ (h u)); [by eapply elem_of_dom_2|]. rewrite <-Eo. by apply D02.
             ++ apply N. rewrite <-Eo. by apply D02.
        * apply elem_of_dom_2 in L as L0. apply elem_of_dom in L0 as [v0 L0]. destruct (L20 _ _ L) as (u & -> & Lu).
          assert (edual u ∉ dom Θ0) as Nu by (intros A; apply N2; rewrite <-Hdh'; by apply D02).
          split.
          -- apply kren_lookup; [done|]. apply LΣ2. by right.
          -- intros [HD'|HRB].
             ++ apply (N0q u); [by eapply elem_of_dom_2|]. rewrite Eq1. by apply elem_of_union_r.
             ++ apply LRB in HRB as (o & Ho & Eo & Hq). symmetry in Eo. apply ech_eq in Eo as [Eo|Eo].
                ** apply N1. by rewrite <-Eo.
                ** apply (NQ (h' u)); [by rewrite Eo, edual_edual in Hq|by eapply elem_of_dom_2]. }
    assert (qfuse h' D' Σ2 (C2, <[i := f]> M) ((Cq ∖ ∅) ∪ ifc_closed Σq' Θ2', <[i := e1']> M')) as Gf.
    { split_and!.
      + eapply fuse_ok_proc; [|exact Hok2]. done.
      + simpl. apply set_eq. intros c. rewrite !elem_of_union, ?difference_empty_L, closed_elem'.
        unfold C2. rewrite set_map_union_L, ?difference_empty_L, elem_of_union, Eq1, elem_of_union.
        assert (∀ x0, x0 ∈ Cp → gch h' x0 = gch h x0) as Eg.
        { intros x0 Hx0. unfold gch. rewrite Hhp; [done|by right]. }
        assert (set_map (gch h') Cp = (set_map (gch h) Cp : gset chan)) as ->.
        { apply set_eq. intros c0. rewrite !elem_of_map. split; intros (x0 & -> & Hx0); exists x0; by rewrite Eg. }
        rewrite (elem_of_map (gch h') (ifc_closed Σ' Θ0)). unfold D'. rewrite elem_of_union. split.
        * intros [[A|A]|(y2 & Hy2 & <- & B)]; [by left; left|by right; left|].
          apply elem_of_dom in Hy2 as [v Hv]. destruct (L20 _ _ Hv) as (o & -> & Lo).
          destruct B as [B|B].
          -- right. right. apply LRB. exists o. split_and!; [by eapply elem_of_dom_2|done|done].
          -- left. right. exists (ech o). split; [apply (ech_gch h' o Hdh')|].
             apply LRb. exists o. split_and!; [by eapply elem_of_dom_2|done|]. apply Hcl; [by eapply elem_of_dom_2|done].
        * intros [[A|(x0 & -> & Hx0)]|[A|A]]; [by left; left| |by left; right|].
          -- apply LRb in Hx0 as (o & Ho & <- & Ho'). right. exists (h' o). split_and!; [by apply D02| |].
             ++ apply (ech_gch h' o Hdh').
             ++ right. rewrite <-Hdh'. by apply D02.
          -- apply LRB in A as (o & Ho & <- & B). right. exists (h' o). split_and!; [by apply D02|done|by left].
      + apply mrel_insert.
        * apply (mrel_mono_in R); [|apply Hr]. intros e0 o o' (k0 & Hk0) Ho Hoo' Ho2.
          assert (¬ (o ∈ dom Θ0 ∨ edual o ∈ dom Θ0)) as Nf.
          { intros Hfr0. assert (∃ o0, o0 ∈ dom Θ0 ∧ ech o0 = ech o) as (o0 & Ho0 & E0).
            { destruct Hfr0 as [?|?]; [by exists o|exists (edual o); by rewrite ech_edual]. }
            apply (proj1 (proj2 (proj2 (Fr o0 Ho0)))). apply elem_of_echans. exists e0.
            split; [apply elem_of_soup; eauto|]. apply elem_of_fchans. rewrite E0. eauto. }
          destruct (Hhd2 o Ho2) as [A|A]; [|done]. rewrite Hhd by done. by apply Hoo'.
        * apply (crel_mono Rs); [|done]. intros o o' _ [A B] Ho2. destruct (Hhd2 o Ho2) as [C|C]; [|by apply B].
          rewrite Hhd by done. by apply A. }
    assert (fside D' Σ2 T (erase (C2, <[i := f]> M))) as Fs2.
    { split_and!; [exact HC2| |].
      - by destruct (proj2 Hs).
      - destruct (proj2 Hs) as [_ Hpf]. intros u Hu Hu'.
        destruct (DΣ2' u Hu) as [A|[A B]], (DΣ2' _ Hu') as [A'|[A' B']].
        * by apply (Hpf u).
        * by apply (NΣ0 u).
        * by apply (proj2 (FΣ u A)).
        * by rewrite edual_edual in B'. }
    simpl. rewrite EΣq0. fold Σq'.
    assert (∃ Ξp', mproj (hifc C2 Ξp') = Σ2 ∧ Pm κ cm j W1 Ξp' T (C2, <[i := f]> M) ∧ hfz cm h' D' Ξp' ∧
      hcrel cm ((Cq ∖ ∅) ∪ ifc_closed Σq' Θ2') (hforget D' (gren h' Ξp')) Ξq') as (Ξp' & EΞp & P2 & Hz2 & Hcr2).
    { destruct (cm_cases cm) as [Hcm|[N HN]].
      - exists (hlift Σ2). split_and!.
        + by rewrite mproj_hifc_hlift by exact HC2.
        + apply (AR j Ψ0 (hlift Σ2) _ Hj Hdj0'); [| |by rewrite Hcm|done].
          * simpl. unfold Θ0 in Hok0. split; [reflexivity|exact Hok0].
          * simpl. fold Θ0 Σ' C2. rewrite mproj_hifc_hlift by exact HC2. done.
        + unfold hfz. by rewrite Hcm.
        + rewrite Hcm. simpl.
          rewrite hifc_hforget by (destruct Gf as (_ & GfC & _); simpl in GfC; rewrite GfC; apply union_subseteq_r).
          rewrite (mproj_hifc_fused h' D' (C2, <[i := f]> M) (hlift Σ2) ((Cq ∖ ∅) ∪ ifc_closed Σq' Θ2'));
            [|simpl; rewrite mproj_hifc_hlift by exact HC2; by destruct Gf|simpl; by destruct Gf as (_ & ? & _)].
          simpl. rewrite mproj_hifc_hlift by exact HC2. rewrite ES2.
          rewrite EΣq0 in HEq'. fold Σq' in HEq'. unfold Θ2'. rewrite <-HEq'. apply senv_eqv_refl.
      - (* mode [Some N]: p receives at the pullback of q's held ends *)
        rewrite HN in Hcntq. cbn [cnt] in Hcntq. rewrite ?EΣq0 in Hcntq. fold Σq' Θ2' in Hcntq.
        destruct Hcntq as (Hwfq & Hcpq & Hmrq & Hrvq).
        destruct Hrvq as (S0q & xq & aq & mq & ξq & Uq & Sq & Ξ1q & Lq & Uq0 & HL1q & EΞ1q & EΞq').
        destruct (lookup_hifc_Some Cp Ξ b ((S0, x), fm)) as [[_ [t LbΞ]] _]; [exact LbΨ|].
        assert (Ξq !! h b = Some (t, ((S0, x), fm))) as B.
        { rewrite hforget_lookup_ifc by done. apply gren_lookup; [apply HkΞ|exact LbΞ]. }
        assert (t = i ∧ S0q = S0 ∧ xq = x ∧ aq = fm.1 ∧ mq = fm.2) as (-> & -> & -> & -> & ->).
        { rewrite Lq in B. injection B as E1 E2 E3 E4. subst. by split_and!. }
        rewrite U0 in Uq0. injection Uq0 as <- <- <-.
        assert (∀ u, u ∈ dom Ξ → h' u = h u) as Hh'Ξ by (intros u Hu; apply Hhd, held_hd, Hu).
        assert (∀ u, u ∈ dom Σ → u ∈ dom Ξ) as HΣΞ.
        { intros u Hu. rewrite dom_mproj in Hu. apply dom_hifc in Hu as [_ Hu]. exact Hu. }
        assert (∀ y2, y2 ∈ dom Ψin → y2 ∉ dom (gren h Ξ)) as NinΞ.
        { intros y2 Hy2 Hy2'. assert (y2 ∈ dom Θ2') as Hy2t by (unfold Θ2'; by rewrite dom_mproj).
          rewrite gren_dom in Hy2' by apply HkΞ. apply elem_of_map in Hy2' as (u & -> & Hu).
          destruct (decide (ech u ∈ Cp)) as [Hcu|Hcu].
          - apply (Nq2 _ Hy2t). rewrite Eq1, gch_ech. apply elem_of_union_l. by apply elem_of_map_2.
          - assert (u ∈ dom Σ) as HuΣ by (rewrite dom_mproj; apply dom_hifc; by split).
            destruct (decide (ech (h u) ∈ D)) as [HD'|HD'].
            + apply (Nq2 _ Hy2t). rewrite Eq1. by apply elem_of_union_r.
            + apply (NΣq2 _ Hy2t). unfold Σq'. rewrite dom_insert_L. apply elem_of_union_r.
              apply elem_of_dom in HuΣ as [v Hv]. apply elem_of_dom. exists v. by apply lookupq. }
        assert (∀ y2, y2 ∈ dom Ψin → y2 ≠ h b) as NY.
        { intros y2 Hy2 ->. apply (NinΞ (h b) Hy2). rewrite gren_dom by apply HkΞ. apply elem_of_map_2. by eapply elem_of_dom_2. }
        assert (∀ u, u ∈ dom Ξ → u ∉ dom Θ0 ∧ edual u ∉ dom Θ0) as NΞ0.
        { intros u Hu. destruct (decide (ech u ∈ Cp)) as [Hcu|Hcu].
          - split; intros A; apply (proj1 (Fr _ A)); [done|by rewrite ech_edual].
          - assert (u ∈ dom Σ) as HuΣ by (rewrite dom_mproj; apply dom_hifc; by split).
            split; intros A; [by apply (proj1 (FΣ u A))|]. apply (proj2 (FΣ _ A)). by rewrite edual_edual. }
        assert (∀ y2 en, Ψin !! y2 = Some en → ∃ o, y2 = h' o ∧ Ψ0 !! o = Some en) as L20m.
        { intros y2 en E. assert ((mren h Ψ ∪ Ψin) !! y2 = Some en) as A by (apply lookup_union_Some_r; [exact Hd2m|exact E]).
          rewrite <-Hrenm in A. destruct (gren_lookup_inv _ _ _ _ A) as (o & -> & Ao).
          apply lookup_union_Some_raw in Ao as [Ao|[_ Ao]]; [|eauto]. exfalso.
          rewrite HhΣ in E by (rewrite dom_mproj; by eapply elem_of_dom_2).
          apply (proj1 (map_disjoint_spec (mren h Ψ) Ψin) Hd2m (h o) en en); [apply gren_lookup; [exact HkΨ|exact Ao]|exact E]. }
        assert (kinj h' Ψ0) as K0.
        { apply (kinj_dom h' (Ψ ∪ Ψ0)); [|exact Hk'Ψ]. rewrite dom_union_L. intros u Hu. by apply elem_of_union_r. }
        assert (mren h' Ψ0 = Ψin) as EΨ0.
        { apply map_eq. intros y2. apply option_eq. intros en. rewrite (gren_lookup_iff h' Ψ0 y2 en K0). split.
          - intros (o & -> & Ho). by apply L02m.
          - intros E. by apply L20m. }
        (* the decrement of p, from q's *)
        assert (hpay i {[b]} Ξ) as Hpi.
        { intros u en E Hu Hid. assert (h u ≠ h b) as Nhu.
          { intros Eu. apply Hu. apply elem_of_singleton. exact (HkΞ u b _ _ E LbΞ Eu). }
          pose proof (hpay_of_hlow _ _ _ _ HL1q) as Hq.
          destruct (decide (ech (h u) ∈ D)) as [HD'|HD'].
          - destruct (Hq (h u) ((sres, en.1.2), en.2)) as [a1 Ha1]; [|rewrite elem_of_singleton; exact Nhu|apply sres_live|by exists a1].
            rewrite lookup_hforget, (gren_lookup h Ξ u _ HkΞ E). simpl. rewrite decide_True, decide_False by done.
            by destruct en as [[? ?] ?].
          - destruct (Hq (h u) en) as [a1 Ha1]; [|rewrite elem_of_singleton; exact Nhu|done|by exists a1].
            rewrite hforget_lookup_ifc by done. by apply gren_lookup; [apply HkΞ|]. }
        set (Ξ1 := hlmax i {[b]} Ξ).
        assert (hlow i {[b]} Ξ Ξ1) as HL1 by (by apply hlmax_hlow).
        set (Ξ1g := hlmax i {[h b]} (gren h Ξ)).
        assert (gren h Ξ1 = Ξ1g) as EΞ1.
        { unfold Ξ1, Ξ1g. rewrite hlmax_gren; [|apply HkΞ|].
          - by rewrite set_map_singleton_L.
          - intros u Hu. apply elem_of_singleton in Hu as ->. by eapply elem_of_dom_2. }
        assert (hlow i {[h b]} (gren h Ξ) Ξ1g) as HL1g.
        { rewrite <-EΞ1. replace ({[h b]} : gset cend) with (set_map h ({[b]} : gset cend) : gset cend) by (by rewrite set_map_singleton_L).
          apply hlow_gren; [apply HkΞ| |exact HL1]. intros u Hu. by apply elem_of_singleton in Hu as ->. }
        assert (dom Ξ1 = dom Ξ) as Hd1 by exact (hlow_dom _ _ _ _ HL1).
        set (Pold := <[b := (i, ((S, x⁺), (fm.2.1, fm.2)))]> Ξ1 ∪ ((λ en, (i, en)) <$> Ψ0)).
        set (Ξp' := hforget (ifc_closed Σ' Θ0) Pold).
        assert (hrecv (ifc_closed Σ' Θ0) i b Ψ0 Ξ Ξp') as Hrv.
        { exists S0, x, fm.1, fm.2, m, U, S, Ξ1. split_and!; [by destruct fm|done|done|done|done]. }
        assert (kinj h' (<[b := (i, ((S, x⁺), (fm.2.1, fm.2)))]> Ξ1)) as Ka.
        { intros o1 o2 v1 v2 E1 E2 Eq.
          assert (∀ o v, <[b := (i, ((S, x⁺), (fm.2.1, fm.2)))]> Ξ1 !! o = Some v → o ∈ dom Ξ) as Dm.
          { intros o v E. apply elem_of_dom_2 in E. rewrite dom_insert_L, Hd1 in E.
            apply elem_of_union in E as [E|E]; [apply elem_of_singleton in E as ->; by eapply elem_of_dom_2|done]. }
          pose proof (Dm _ _ E1) as D1. pose proof (Dm _ _ E2) as D2.
          rewrite !Hh'Ξ in Eq by done. apply elem_of_dom in D1 as [w1 W1'], D2 as [w2 W2'].
          exact (HkΞ o1 o2 w1 w2 W1' W2' Eq). }
        assert (kinj h' Pold) as Kp'.
        { apply kinj_union; [exact Ka| |].
          - apply (kinj_dom h' Ψ0); [by rewrite dom_fmap_L|exact K0].
          - intros o1 o2 Ho1 Ho2 Eq. rewrite dom_fmap_L in Ho2.
            assert (o1 ∈ dom Ξ) as Ho1'.
            { rewrite dom_insert_L, Hd1 in Ho1. apply elem_of_union in Ho1 as [E|E]; [apply elem_of_singleton in E as ->; by eapply elem_of_dom_2|done]. }
            apply elem_of_dom in Ho2 as [en2 E2]. apply (NinΞ (h' o2)); [by eapply elem_of_dom_2, L02m|].
            rewrite <-Eq, Hh'Ξ by done. rewrite gren_dom by apply HkΞ. by apply elem_of_map_2. }
        set (Ain := (λ en : mentry, (i, en)) <$> Ψin).
        assert (gren h' Pold = <[h b := (i, ((S, x⁺), (fm.2.1, fm.2)))]> Ξ1g ∪ Ain) as Egq.
        { unfold Pold. rewrite gren_union by exact Kp'. rewrite gren_insert by exact Ka.
          rewrite (gren_ext h' h Ξ1) by (intros u Hu; apply Hh'Ξ; by rewrite <-Hd1).
          rewrite EΞ1, (Hh'Ξ b) by (by eapply elem_of_dom_2).
          rewrite gren_arrive by exact K0. by rewrite EΨ0. }
        assert (hforget D Ain = Ain) as EAin.
        { apply map_eq. intros k. rewrite lookup_hforget. unfold Ain. rewrite lookup_fmap.
          destruct (Ψin !! k) as [en|] eqn:Ek; simpl; [|done]. rewrite decide_False; [done|]. intros A.
          apply (Nq2 k); [unfold Θ2'; rewrite dom_mproj; by eapply elem_of_dom_2|by apply HDq]. }
        assert (<[h b := (i, ((S, x⁺), (fm.2.1, fm.2)))]> Ξ1g ##ₘ Ain) as DAin.
        { apply map_disjoint_spec. intros k a1 a2 A1 A2. unfold Ain in A2. rewrite lookup_fmap in A2.
          destruct (Ψin !! k) eqn:Ek; [|done]. pose proof (NY k (elem_of_dom_2 _ _ _ Ek)) as Nk1.
          rewrite lookup_insert_ne in A1 by (by apply not_eq_sym). unfold Ξ1g in A1. rewrite lookup_hlmax in A1.
          apply (NinΞ k (elem_of_dom_2 _ _ _ Ek)). apply elem_of_dom. destruct (gren h Ξ !! k); [by eexists|done]. }
        assert (Ξq' = hforget (ifc_closed Σq' Θ2') (hforget D (gren h' Pold))) as EΞq'2.
        { rewrite EΞq', EΞ1q, Egq. f_equal; [simpl; by rewrite EΣq0|]. rewrite hforget_union_disj by exact DAin.
          rewrite EAin, hforget_insert by done. unfold Ξ1g. by rewrite hlmax_hforget. }
        assert (∀ c, c ∈ ifc_closed Σq' Θ2' → c ∉ Cq) as KqC.
        { intros c (y2 & Hy2 & <- & _)%closed_elem'. by apply Nq2. }
        set (GK := (set_map (gch h') (ifc_closed Σ' Θ0) : gset chan)).
        assert (∀ c, c ∈ GK → c ∉ Cq) as KpC.
        { intros c (c0 & -> & Hc0)%elem_of_map. apply LRb in Hc0 as (o & Ho & <- & _).
          rewrite <-(ech_gch h' o Hdh'). by apply N0q. }
        assert (∀ c, c ∈ RB → c ∉ Cq) as RBC.
        { intros c (o & Ho & <- & _)%LRB. by apply N0q. }
        assert (∀ c, c ∈ (set_map (gch h') Cp : gset chan) → c ∈ Cq) as CpC.
        { intros c (c0 & -> & Hc0)%elem_of_map. assert (gch h' c0 = gch h c0) as -> by (unfold gch; rewrite Hhp; [done|by right]).
          rewrite Eq1. apply elem_of_union_l. by apply elem_of_map_2. }
        assert (∀ c, c ∈ D' ∪ GK ↔ c ∈ ifc_closed Σq' Θ2' ∪ D) as HKeq.
        { intros c. destruct Gf as (_ & GfC & _). simpl in GfC.
          assert (c ∈ Cq ∖ ∅ ∪ ifc_closed Σq' Θ2' ↔ c ∈ set_map (gch h') C2 ∪ D') as Ec by (by rewrite GfC).
          unfold C2 in Ec. rewrite set_map_union_L, !elem_of_union, ?difference_empty_L in Ec.
          rewrite ?difference_empty_L in Ec. fold GK in Ec. unfold D' in Ec |- *. rewrite !elem_of_union in Ec |- *.
          destruct (decide (c ∈ Cq)) as [Hcq|Hcq].
          - assert (c ∉ ifc_closed Σq' Θ2') as A1 by (intros A; by apply (KqC c A)).
            assert (c ∉ RB) as A2 by (intros A; by apply (RBC c A)).
            assert (c ∉ GK) as A3 by (intros A; by apply (KpC c A)).
            rewrite !elem_of_union. clear -A1 A2 A3. tauto.
          - assert (c ∉ D) as A1 by (intros A; apply Hcq; by apply HDq).
            assert (c ∉ (set_map (gch h') Cp : gset chan)) as A2 by (intros A; apply Hcq; by apply CpC).
            rewrite ?elem_of_union in Ec. rewrite ?elem_of_union. clear -Ec Hcq A1 A2. tauto. }
        assert (∀ u, u ∈ dom Θ0 → u ∈ dom Pold) as DP0.
        { intros u Hu. unfold Pold. rewrite dom_union_L, dom_fmap_L. apply elem_of_union_r. unfold Θ0 in Hu. by rewrite dom_mproj in Hu. }
        assert (∀ u1 u2, u1 ∈ dom Pold → u2 ∈ dom Pold → h' u1 = h' u2 → u1 = u2) as KP.
        { intros u1 u2 [v1 V1]%elem_of_dom [v2 V2]%elem_of_dom. exact (Kp' u1 u2 v1 v2 V1 V2). }
        assert (∀ o, o ∈ dom Pold → ech (h' o) ∈ GK → ech o ∈ ifc_closed Σ' Θ0) as HKo.
        { intros o Ho (c & Ec & Hc9)%elem_of_map. apply LRb in Hc9 as (o2 & Ho2 & <- & Ho2').
          rewrite <-(ech_gch h' o2 Hdh') in Ec. apply LRb. exists o2. split_and!; [done| |done].
          apply ech_eq in Ec as [Ec|Ec].
          - by rewrite (KP o2 o (DP0 o2 Ho2) Ho Ec).
          - assert (o = edual o2) as -> by (apply KP; [done|by apply DP0|by rewrite Hdh', Ec, edual_edual]).
            by rewrite ech_edual. }
        assert (hforget D' (gren h' Ξp') = Ξq') as Egq'.
        { rewrite EΞq'2, hforget_hforget. unfold Ξp'.
          rewrite <-(gren_hforget h' (GK) (ifc_closed Σ' Θ0) Pold Kp').
          - rewrite hforget_hforget. apply map_eq. intros k. apply hforget_lookup_ext. apply HKeq.
          - intros o Ho. split; [by apply HKo|]. intros A. rewrite (ech_gch h' o Hdh'). by apply elem_of_map_2. }
        assert (mproj (hifc C2 Ξp') = Σ2) as EΞp.
        { unfold C2, Σ2, Σ', Θ0. rewrite ?difference_empty_L.
          exact (hrecv_env _ i b Ψ0 Ξ Ξp' Cp S0 x fm m U S LbΞ U0 Nb Hrv (union_subseteq_r _ _) Hdj0' Hok0). }
        (* the arrivals at p *)
        assert (mrecv_ok (<[b := ((S, x⁺), (fm.2.1, fm.2))]> (hview Ξ)) Ψ0) as Hmr0.
        { intros o en en' E E'. assert (o ∈ dom Θ0) as Ho by (unfold Θ0; rewrite dom_mproj; by eapply elem_of_dom_2).
          apply (Hmrq (h' o) en en'); [by apply L02m|].
          apply lookup_union_Some_raw in E' as [A|[_ A]].
          - exfalso. assert (edual o ∈ dom Ξ) as Hd.
            { apply elem_of_dom_2 in A. rewrite dom_insert_L in A. apply elem_of_union in A as [A|A].
              - apply elem_of_singleton in A as ->. by eapply elem_of_dom_2.
              - unfold hview in A. by rewrite dom_fmap_L in A. }
            apply (proj2 (NΞ0 _ Hd)). by rewrite edual_edual.
          - rewrite <-Hdh'. apply lookup_union_Some_raw. right. split; [|by apply L02m].
            assert (h' (edual o) ∈ dom Ψin) as Hy by (eapply elem_of_dom_2, L02m, A).
            rewrite lookup_insert_ne by (by apply not_eq_sym, NY).
            unfold hview. rewrite lookup_fmap. apply fmap_None. apply not_elem_of_dom. intros A'.
            apply (NinΞ _ Hy). by apply (dom_hforget D). }
        (* the fused pairs of the successor *)
        assert (kinj h Ξ1) as K1 by (apply (kinj_dom h Ξ); [by rewrite Hd1|apply HkΞ]).
        assert (mdpairs D (hview Ξ1g)) as Md1.
        { rewrite <-EΞ1, hview_gren by exact K1. apply (hdpairs_mdpairs h D Ξ1 K1).
          apply (hdpairs_shD h D Ξ); [exact (hshD_hlow _ _ _ _ _ _ HL1)|exact (HzN N HN)]. }
        assert (∀ z he, ech z ∉ D → (<[h b := (i, ((S, x⁺), (fm.2.1, fm.2)))]> Ξ1g) !! z = Some he →
          ∃ en0, (<[h b := ((S, x⁺), (fm.2.1, fm.2))]> (hview Ξq)) !! z = Some en0 ∧
            en0.1 = he.2.1 ∧ en0.2.2 = he.2.2.2) as Hsh.
        { intros z he Hz9 E. destruct (decide (z = h b)) as [->|Nz].
          - rewrite lookup_insert_eq in E. injection E as <-. exists ((S, x⁺), (fm.2.1, fm.2)). by rewrite lookup_insert_eq.
          - rewrite lookup_insert_ne in E by (by apply not_eq_sym). rewrite lookup_insert_ne by (by apply not_eq_sym).
            destruct (hshD_hlow id {[ech z]} _ _ _ _ HL1g z he E) as (he0 & E0 & Q1 & Q2); [by apply elem_of_singleton|].
            exists he0.2. split_and!; [unfold hview; by rewrite lookup_fmap, hforget_lookup_ifc, E0|done|done]. }
        set (Zq := <[h b := (i, ((S, x⁺), (fm.2.1, fm.2)))]> Ξ1g ∪ Ain).
        assert (∀ y2, y2 ∈ dom Ψin → hview Zq !! y2 = Ψin !! y2) as LQy.
        { intros y2 Hy2. pose proof (NY y2 Hy2) as Ny1. unfold hview, Zq, Ain. rewrite lookup_fmap, lookup_arrive_r.
          - by destruct (Ψin !! y2).
          - rewrite lookup_insert_ne by (by apply not_eq_sym). unfold Ξ1g. rewrite lookup_hlmax.
            apply fmap_None. apply not_elem_of_dom. by apply NinΞ. }
        assert (∀ z, Ψin !! z = None → hview Zq !! z = snd <$> (<[h b := (i, ((S, x⁺), (fm.2.1, fm.2)))]> Ξ1g) !! z) as LQz.
        { intros z Hzz. unfold hview, Zq, Ain. by rewrite lookup_fmap, lookup_arrive_l by exact Hzz. }
        assert (∀ a0 b0 b1, b1.1 = b0.1 → b1.2.2 = b0.2.2 → mpairi a0 b0 → mpairi a0 b1) as Mtr.
        { intros a0 b0 b1 E1 E2. apply mpairi_shape; done. }
        assert (mdpairs D' (hview Zq)) as Mdq.
        { intros k en en' HkK E E'. apply elem_of_union in HkK as [HkD|HkR].
          - assert (∀ z, ech z ∈ D → Ψin !! z = None) as NΨD.
            { intros z Hzz. apply not_elem_of_dom. intros A. apply (Nq2 z); [unfold Θ2'; by rewrite dom_mproj|].
              rewrite Eq1. by apply elem_of_union_r. }
            assert (∀ z, ech z ∈ D → h b ≠ z) as NbD by (intros z Hzz <-; done).
            assert (ech (edual k) ∈ D) as HkD' by (by rewrite ech_edual).
            rewrite (LQz k (NΨD k HkD)), lookup_insert_ne in E by (by apply NbD).
            rewrite (LQz (edual k) (NΨD _ HkD')), lookup_insert_ne in E' by (by apply NbD).
            apply (Md1 k en en' HkD); unfold hview; by rewrite lookup_fmap.
          - apply LRB in HkR as (o & Ho & Eo & Hq).
            assert (h' o ∈ dom Ψin) as Hy by (pose proof (D02 o Ho) as A; unfold Θ2' in A; by rewrite dom_mproj in A).
            assert (edual (h' o) ∈ dom (<[h b := (i, ((S, x⁺), (fm.2.1, fm.2)))]> Ξ1g)) as Hy'.
            { rewrite dom_insert_L, (hlow_dom _ _ _ _ HL1g), (gren_dom h Ξ) by apply HkΞ.
              unfold Σq' in Hq. rewrite dom_insert_L in Hq. apply elem_of_union in Hq as [Hq|Hq]; [by apply elem_of_union_l|].
              apply elem_of_union_r. apply elem_of_dom in Hq as [v Hv]. destruct (lookupq_inv _ _ Hv) as (u & -> & Hu & _).
              apply elem_of_map_2. apply HΣΞ. by eapply elem_of_dom_2. }
            assert (Ψin !! edual (h' o) = None) as Nd.
            { apply not_elem_of_dom. intros A. apply (NΣq2 (edual (h' o))); [unfold Θ2'; by rewrite dom_mproj|done]. }
            assert (ech (edual (h' o)) ∉ D) as NDo by (rewrite ech_edual; intros A; apply (N0q o Ho); by apply HDq).
            apply elem_of_dom in Hy' as [he Ehe]. destruct (Hsh _ _ NDo Ehe) as (en0 & E0 & Q1 & Q2).
            apply elem_of_dom in Hy as [eny Ey].
            assert (mpairi eny en0) as Mp.
            { apply (Hmrq (h' o) eny en0 Ey). apply lookup_union_Some_raw. left. exact E0. }
            assert (hview Zq !! edual (h' o) = Some he.2) as Ed by (by rewrite (LQz _ Nd), Ehe).
            assert (hview Zq !! h' o = Some eny) as Ey' by (rewrite LQy; [done|by eapply elem_of_dom_2]).
            apply ech_eq in Eo as [-> | ->].
            + rewrite Ey' in E. injection E as <-. rewrite Ed in E'. injection E' as <-.
              apply (Mtr eny en0 he.2); [done|done|exact Mp].
            + rewrite Ed in E. injection E as <-. rewrite edual_edual, Ey' in E'. injection E' as <-.
              apply mpairi_sym. apply (Mtr eny en0 he.2); [done|done|exact Mp]. }
        assert (∀ o, ech (h' o) ∈ D' → ech o ∉ ifc_closed Σ' Θ0) as NKD.
        { intros o HoD Ho. apply LRb in Ho as (o2 & Ho2 & Eo2 & Ho2'). apply ech_eq in Eo2.
          assert (o ∈ dom Θ0 ∧ edual o ∈ dom Θ0) as [A1 A2].
          { destruct Eo2 as [->| ->]; [done|by rewrite edual_edual]. }
          apply elem_of_union in HoD as [HoD|HoR]; [apply (N0q o A1); by apply HDq|].
          apply LRB in HoR as (o3 & Ho3 & Eo3 & Hq3). symmetry in Eo3. apply ech_eq in Eo3 as [E3|E3].
          - apply (NΣq2 (edual (h' o3))); [|done]. rewrite E3, <-Hdh'. by apply D02.
          - apply (NΣq2 (edual (h' o3))); [|done]. rewrite E3, edual_edual. by apply D02. }
        exists Ξp'. split_and!.
        + exact EΞp.
        + apply (AR j Ψ0 Ξp' _ Hj Hdj0'); [| |rewrite HN; cbn [cnt]; split_and!|done].
          * simpl. unfold Θ0 in Hok0. split; [reflexivity|exact Hok0].
          * simpl. fold Θ0 Σ' C2. exact EΞp.
          * intros o en E. apply (Hwfq (h' o)). by apply L02m.
          * intros o en E. apply (Hcpq (h' o)). by apply L02m.
          * exact Hmr0.
          * exact Hrv.
        + unfold hfz. rewrite HN. cbn [cnt]. apply (hdpairs_shD h' D' Pold).
          * intros o he' E HD'. unfold Ξp' in E. rewrite hforget_lookup_ifc in E by (by apply NKD). by exists he'.
          * apply (hdpairs_mdpairs h' D' Pold Kp'). rewrite <-hview_gren by exact Kp'. rewrite Egq. exact Mdq.
        + rewrite HN. simpl. exact Egq'. }
    apply (HL j (c_take_lt κ n j Hj) W1 Ξp' T (C2, <[i := f]> M) _ h' D' Ξq' P2).
    - simpl. rewrite EΞp. exact Fs2.
    - simpl. rewrite EΞp. exact Gf.
    - exact Hz2.
    - exact Hcr2.
  Qed.

  Local Lemma pirred_q : pirred p → Ξ = ∅ ∧ pirred (erase (Cq, M')) ∧
    ∀ v E, erase (Cp, M) = (∅, {[+ v +]} ⊎ E) → (∀ e, e ∈ E → e = EUnit) →
      ∃ v' E', erase (Cq, M') = (∅, {[+ v' +]} ⊎ E') ∧ crel R v v' ∧ (∀ e, e ∈ E' → e = EUnit).
  Proof.
    intros Hi. destruct HC as (Hs0 & _ & _). destruct (Hs0 Hi) as (v & E & Ep & Hv & HE).
    pose proof (Vm_tfree_nil κ cm _ _ _ _ _ HT Hv) as EΨ. simpl in EΨ.
    assert (Cp = ∅) as ECp by (simpl in Ep; by injection Ep as -> _).
    assert (Ξ = ∅) as EΞ.
    { apply map_eq. intros o. rewrite lookup_empty. destruct (Ξ !! o) as [[t en]|] eqn:E0; [|done]. exfalso.
      assert (hifc Cp Ξ !! o = Some en) as A by (apply lookup_hifc_Some; split; [rewrite ECp; set_solver|eauto]).
      by rewrite EΨ, lookup_empty in A. }
    assert (Σ = ∅) as EΣ by (rewrite EΨ; unfold mproj; apply fmap_empty).
    assert (D = ∅) as HD0'.
    { apply dpairs_empty. rewrite <-(kren_empty h), <-EΣ. apply Hdp. }
    assert (Cq = ∅) as ECq by (rewrite Eq1, HD0', ECp; set_solver).
    assert (∀ v0 E0, erase (Cp, M) = (∅, {[+ v0 +]} ⊎ E0) → (∀ e, e ∈ E0 → e = EUnit) →
      ∃ v' E', erase (Cq, M') = (∅, {[+ v' +]} ⊎ E') ∧ crel R v0 v' ∧ (∀ e, e ∈ E' → e = EUnit)) as Hrel.
    { intros v0 E0 Ep0 HE0. unfold erase in Ep0. simpl in Ep0. injection Ep0 as _ Hsx.
      rewrite (comm_L (⊎)) in Hsx. destruct (soup_extract M E0 v0 Hsx) as (i0 & Hi0 & Hdel).
      destruct (mrel_lookup R M M' i0 v0 Hr Hi0) as (v' & Hi' & Hcv).
      exists v', (soup (delete i0 M')). split_and!.
      - unfold erase. simpl. rewrite ECq. f_equal. rewrite (soup_delete M' i0 v' Hi'). multiset_solver.
      - done.
      - intros e' He'. apply elem_of_soup in He' as [k Hk]. apply lookup_delete_Some in Hk as [Nk Hk].
        destruct (mrel_lookup_r R M M' k e' Hr Hk) as (e0 & Hk0 & Hc0).
        assert (e0 ∈ E0) as He0 by (rewrite <-Hdel; apply elem_of_soup; exists k; by rewrite lookup_delete_ne).
        rewrite (HE0 e0 He0) in Hc0. by inversion Hc0. }
    split_and!; [done| |done].
    destruct (Hrel v E Ep HE) as (v' & E' & Eq' & Hcv & HE'). rewrite Eq'.
    intros π p' (q0 & ev & q1 & Hq0 & Hst & _).
    destruct (istep_parts_nonempty _ _ _ Hst) as [t Ht].
    destruct (istep_parts_some _ _ _ _ Hst Ht) as [et Het].
    destruct (istep_actor _ _ _ _ et Hst Ht Het) as (α & et' & Hst0 & _).
    apply (val_no_tstep et α et' Hst0).
    assert (et ∈ {[+ v' +]} ⊎ E') as Hin.
    { assert (et ∈ soup q0.2) as A by (apply elem_of_soup; eauto). unfold erase in Hq0. by injection Hq0 as _ <-. }
    apply gmultiset_elem_of_disj_union in Hin as [Hin|Hin].
    - apply gmultiset_elem_of_singleton in Hin as ->. rewrite <-(crel_val _ _ _ Hcv). by eapply Vm_val.
    - by rewrite (HE' et Hin).
  Qed.

  Local Lemma offer_q i σ q' : istep (Cq, M') (EvOffer i σ) q' →
    ∃ e' e1', M' !! i = Some e' ∧ tstep e' (LSess σ) e1' ∧ subjs σ ## Cq ∧ q' = (Cq ∖ sentc σ, <[i := e1']> M').
  Proof.
    intros Hst. remember (EvOffer i σ) as ev eqn:Eev. remember (Cq, M') as qc eqn:Eqc.
    destruct Hst; try discriminate. injection Eev as -> ->. injection Eqc as -> ->. eauto 10.
  Qed.

  (** A redex of q stands opposite a redex of p. *)
  Local Lemma waits_back s o' : waits (Cq, M') s o' → ∃ o, waits (Cp, M) s o ∧ R o o'.
  Proof.
    intros (e' & σ' & f' & He' & Hst & Ho'). simpl in He'.
    destruct (mrel_lookup_r R M M' s e' Hr He') as (e & He & Hc).
    destruct (thread_back R e e' _ f' Hc Hst) as (a & a' & Ha & Ha' & Har & Hoff').
    destruct a' as [| | |v0|o0|o0 v0|o0|z1 z2|o0 k0|o0|od9]; destruct σ' as [o1 w|o1 w|o1|o1 k|o1 k|os];
      simpl in Hoff'; try done; destruct a as [| | |v1|b0|b0 v1|b0|b1 b2|b0 k1|b0|od8]; simpl in Har; try done.
    - destruct Hoff' as [<- Hv]. destruct (act_offer e _ (LSess (SRecv b0 w)) Ha (conj eq_refl Hv)) as [f Hff].
      exists b0. split; [exists e, (SRecv b0 w), f; simpl; split_and!; [done|done|set_solver]|].
      simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
    - destruct Hoff' as [<- <-]. destruct Har as [Rb _].
      destruct (act_offer e _ (LSess (SSend b0 v1)) Ha (conj eq_refl eq_refl)) as [f Hff].
      exists b0. split; [exists e, (SSend b0 v1), f; simpl; split_and!; [done|done|set_solver]|].
      simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
    - subst o1. destruct (act_offer e _ (LSess (SClose b0)) Ha eq_refl) as [f Hff].
      exists b0. split; [exists e, (SClose b0), f; simpl; split_and!; [done|done|set_solver]|].
      simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
    - destruct Har as [R1 R2]. destruct (act_offer e _ (LSess (SLink ({[b1]} ∪ {[b2]}))) Ha eq_refl) as [f Hff].
      subst os. apply elem_of_union in Ho' as [Ho'|Ho']; apply elem_of_singleton in Ho' as ->;
        [exists b1|exists b2]; (split; [|done]); exists e, (SLink ({[b1]} ∪ {[b2]})), f; simpl; split_and!; try done; set_solver.
    - destruct Hoff' as [<- <-]. destruct Har as [Rb ->].
      destruct (act_offer e _ (LSess (SSel b0 k0)) Ha (conj eq_refl eq_refl)) as [f Hff].
      exists b0. split; [exists e, (SSel b0 k0), f; simpl; split_and!; [done|done|set_solver]|].
      simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
    - subst o1. destruct (act_offer e _ (LSess (SBra b0 k)) Ha eq_refl) as [f Hff].
      exists b0. split; [exists e, (SBra b0 k), f; simpl; split_and!; [done|done|set_solver]|].
      simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
  Qed.

  (** A session step of q stands opposite one of p of the same kind. *)
  Local Lemma sess_back s o' e' σ' f' : M' !! s = Some e' → tstep e' (LSess σ') f' → o' ∈ sends σ' →
    ∃ o e σ f, M !! s = Some e ∧ tstep e (LSess σ) f ∧ o ∈ sends σ ∧ R o o' ∧ lsame σ σ'.
  Proof.
    intros He' Hst Ho'.
    destruct (mrel_lookup_r R M M' s e' Hr He') as (e & He & Hc).
    destruct (thread_back R e e' _ f' Hc Hst) as (a & a' & Ha & Ha' & Har & Hoff').
    destruct a' as [| | |v0|o0|o0 v0|o0|z1 z2|o0 k0|o0|od9]; destruct σ' as [o1 w|o1 w|o1|o1 k|o1 k|os];
      simpl in Hoff'; try done; destruct a as [| | |v1|b0|b0 v1|b0|b1 b2|b0 k1|b0|od8]; simpl in Har; try done.
    - destruct Hoff' as [<- Hv]. destruct (act_offer e _ (LSess (SRecv b0 w)) Ha (conj eq_refl Hv)) as [f Hff].
      exists b0, e, (SRecv b0 w), f. split_and!; [done|done|simpl; set_solver| |exact I].
      simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
    - destruct Hoff' as [<- <-]. destruct Har as [Rb _].
      destruct (act_offer e _ (LSess (SSend b0 v1)) Ha (conj eq_refl eq_refl)) as [f Hff].
      exists b0, e, (SSend b0 v1), f. split_and!; [done|done|simpl; set_solver| |exact I].
      simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
    - subst o1. destruct (act_offer e _ (LSess (SClose b0)) Ha eq_refl) as [f Hff].
      exists b0, e, (SClose b0), f. split_and!; [done|done|simpl; set_solver| |exact I].
      simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
    - destruct Har as [R1 R2]. destruct (act_offer e _ (LSess (SLink ({[b1]} ∪ {[b2]}))) Ha eq_refl) as [f Hff].
      subst os. apply elem_of_union in Ho' as [Ho'|Ho']; apply elem_of_singleton in Ho' as ->;
        [exists b1|exists b2]; exists e, (SLink ({[b1]} ∪ {[b2]})), f; split_and!; try done; try exact I; simpl; set_solver.
    - destruct Hoff' as [<- <-]. destruct Har as [Rb ->].
      destruct (act_offer e _ (LSess (SSel b0 k0)) Ha (conj eq_refl eq_refl)) as [f Hff].
      exists b0, e, (SSel b0 k0), f. split_and!; [done|done|simpl; set_solver| |exact I].
      simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
    - subst o1. destruct (act_offer e _ (LSess (SBra b0 k)) Ha eq_refl) as [f Hff].
      exists b0, e, (SBra b0 k), f. split_and!; [done|done|simpl; set_solver| |exact I].
      simpl in Ho'. apply elem_of_singleton in Ho' as ->. done.
  Qed.

  Local Lemma link_fwd s : link_at (Cp, M) s → link_at (Cq, M') s.
  Proof.
    intros (e & os & f & He & Hst). simpl in He. destruct (mrel_lookup R M M' s e Hr He) as (e' & He' & Hc).
    destruct (act_step _ _ _ Hst) as (a & Ha & Hoa). destruct (offers_link _ _ Hoa) as (b1 & b2 & -> & ->).
    destruct (crel_act R e e' Hc) as [[E _]|(a0 & a' & E & Ha' & Har)]; [congruence|].
    rewrite Ha in E. injection E as <-. destruct a' as [| | |v0|o0|o0 v0|o0|z1 z2|o0 k0|o0|od9]; simpl in Har; try done.
    destruct (act_offer e' (ALink z1 z2) (LSess (SLink ({[z1]} ∪ {[z2]}))) Ha' eq_refl) as [f' Hf'].
    by exists e', ({[z1]} ∪ {[z2]}), f'.
  Qed.

  (** A session step that is not a link: its thread has no link redex. *)
  Local Lemma notlink_p s e σ f : M !! s = Some e → tstep e (LSess σ) f → ¬ slink σ → ¬ link_at (Cp, M) s.
  Proof.
    intros He Hst Nl (e0 & os & f0 & He0 & Hst0). simpl in He0. rewrite He in He0. injection He0 as <-.
    destruct (act_step _ _ _ Hst) as (a & Ha & Hoa). destruct (act_step _ _ _ Hst0) as (a' & Ha' & Hoa').
    rewrite Ha in Ha'. injection Ha' as <-. destruct (offers_link _ _ Hoa') as (b1 & b2 & -> & _).
    destruct σ; simpl in Hoa; try done.
  Qed.

  Lemma skind_live σ S0 : skind σ S0 → ¬ slink σ → ¬ idle S0.
  Proof.
    unfold idle. destruct σ; simpl; intros Hk Nl; try done.
    - destruct Hk as (? & ? & ? & ->). done.
    - destruct Hk as (? & ? & ? & ->). done.
    - by rewrite Hk.
    - destruct Hk as (? & ? & ->). done.
    - destruct Hk as (? & ? & ->). done.
  Qed.

  (** An end of a link redex of p that p does not restrict is held. *)
  Local Lemma link_held N s e os f o : cm = Some N → M !! s = Some e → tstep e (LSess (SLink os)) f →
    o ∈ os → ech o ∉ Cp → o ∈ dom Ξ.
  Proof.
    intros HN He Hst Ho Nc. destruct (act_step _ _ _ Hst) as (a & Ha & Hoa).
    destruct (offers_link _ _ Hoa) as (b1 & b2 & -> & ->).
    assert (∃ z, ({[b1]} ∪ {[b2]} : gset cend) = {[o]} ∪ {[z]}) as [z Ez].
    { apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_singleton in Ho as ->; [by exists b2|exists b1; set_solver]. }
    rewrite Ez in Hst. pose proof HC as (_ & _ & _ & Htau & _ & _ & _ & _ & _ & Hlnk & _).
    destruct (decide (ech z ∈ Cp)) as [Hz0|Hz0].
    - assert (tstep e (LSess (SLink ({[z]} ∪ {[o]}))) f) as Hst' by (by rewrite (comm_L (∪) {[z]})).
      pose proof (p_act_link Cp M s e z o f He Hst' Hz0) as St.
      destruct (Htau _ _ St eq_refl (λ Hd0, Hd0)) as (W' & Ξ' & _ & Hht & _).
      { simpl. intros c Hc1 Hc2. apply elem_of_difference in Hc1 as [Hc1 _]. by apply (HC1 c). }
      rewrite HN in Hht. destruct Hht as (Ξ00 & (Ξ0 & Hs0 & _) & _). simpl in Hs0.
      destruct Hs0 as [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & E1 & E2 & _)|(_ & _ & Hs0)]; [by eapply elem_of_dom_2|].
      destruct (Hs0 Nc) as (t & j & S2 & x & fm & _ & _ & E & _). by eapply elem_of_dom_2.
    - assert (istep (Cp, M) (EvOffer s (SLink ({[o]} ∪ {[z]}))) (Cp ∖ ∅, <[s := f]> M)) as St.
      { eapply p_act_session; [done|exact Hst|]. simpl. intros c (u & -> & Hu)%elem_of_map Hc.
        apply elem_of_union in Hu as [Hu|Hu]; apply elem_of_singleton in Hu as ->; done. }
      destruct (Hlnk _ _ _ St) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Ξ' & Eos & _ & L1 & L2 & _).
      assert (o = o1 ∨ o = o2) as [->| ->].
      { assert (o ∈ ({[o1]} ∪ {[o2]} : gset cend)) as A by (rewrite <-Eos; apply elem_of_union_l, elem_of_singleton; done).
        clear -A. set_solver. }
      + apply lookup_hifc_Some in L1 as [_ [t L1]]. by eapply elem_of_dom_2.
      + apply lookup_hifc_Some in L2 as [_ [t L2]]. by eapply elem_of_dom_2.
  Qed.

  (** The entries of q are those of p, renamed, at the restricted protocol on D. *)
  Local Lemma HqL o' he : Ξq !! o' = Some he → ∃ u he0, o' = h u ∧ Ξ !! u = Some he0 ∧ he0.1 = he.1 ∧
    he0.2.1.2 = he.2.1.2 ∧ he0.2.2 = he.2.2 ∧ (ech o' ∉ D → he0 = he) ∧ (ech o' ∈ D → ¬ idle he0.2.1.1).
  Proof.
    intros E. apply hforget_lookup_Some in E as (he0 & E0 & Hc). destruct (gren_lookup_inv _ _ _ _ E0) as (u & -> & Hu).
    exists u, he0. destruct Hc as [[ND ->]|(HD & Hi & ->)]; split_and!; try done.
  Qed.

  (** A non-link redex of p is held by its thread, and its renamed end is held in q. *)
  Local Lemma redex_q N s o : cm = Some N → waits (Cp, M) s o → ¬ link_at (Cp, M) s →
    ∃ en, Ξ !! o = Some (s, en) ∧ Ξq !! h o = Some (s, ((if decide (ech (h o) ∈ D) then sres else en.1.1, en.1.2), en.2)).
  Proof.
    intros HN Hw Hnl. destruct (hk_redex (HokN N HN) s o Hw (or_intror Hnl)) as [en E].
    exists en. split; [done|]. rewrite lookup_hforget, (gren_lookup h Ξ o _ HkΞ E). simpl.
    destruct (decide (ech (h o) ∈ D)) as [HD|ND]; [|by destruct en as [[? ?] ?]].
    assert (¬ idle en.1.1) as Hl.
    { destruct Hw as (e & σ & f & He & Hst & Ho). simpl in He.
      assert (¬ slink σ) as Nl by (intros Hl; apply Hnl; destruct σ; try done; by exists e, os, f).
      assert (ech o ∉ Cp) as Nc by (intros Hp; by apply (notD o Hp)).
      pose proof HC as (_ & _ & _ & HS).
      apply (skind_live σ); [|done]. apply (ifc_kind _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HS He Hst Ho Nc).
      by rewrite lookup_hview, E. }
    by rewrite decide_False by done.
  Qed.

  (** P-Held of q. *)
  Local Lemma hok_q N : cm = Some N → hok T (Cq, M') Ξq.
  Proof.
    intros HN. pose proof (HokN N HN) as Hk0. pose proof HkΞ as KΞ.
    assert (∀ o', ech o' ∈ Cq → ech o' ∉ D → ∃ u, o' = h u ∧ ech u ∈ Cp) as Hres.
    { intros o' Ho' ND. rewrite Eq1 in Ho'. apply elem_of_union in Ho' as [Ho'|Ho']; [|done].
      apply elem_of_map in Ho' as (c & Ec & Hc). unfold gch in Ec.
      apply ech_eq in Ec as [Ec|Ec]; [exists (EPos c); split; [by rewrite Ec|done]|exists (ENeg c); split; [|done]].
      change (ENeg c) with (edual (EPos c)). by rewrite Hd, Ec, edual_edual. }
    assert (∀ u S x, Σ !! u = Some (S, x) → ∃ t fm, Ξ !! u = Some (t, ((S, x), fm))) as HΣΞ.
    { intros u S x L. apply lookup_mproj_Some in L as [fm L]. apply lookup_hifc_Some in L as [_ [t L]]. eauto. }
    assert (∀ o', ech o' ∈ D → ∃ u u' S x S', o' = h u ∧ edual o' = h u' ∧ Σ !! u = Some (S, x) ∧ Σ !! u' = Some (S', x‾))
      as HresD.
    { intros o' HD. destruct (Hdp o' HD) as (S & x & S' & K1 & K2 & _).
      destruct (kren_lookup_inv _ _ _ _ K1) as (u & -> & L1). destruct (kren_lookup_inv _ _ _ _ K2) as (u' & E2 & L2).
      by exists u, u', S, x, S'. }
    assert (∀ u t en, gren h Ξ !! h u = Some (t, en) → u ∈ dom Ξ → Ξ !! u = Some (t, en)) as Hback.
    { intros u t en E Hu. by apply (gren_lookup_held h Ξ). }
    assert (∀ u, u ∈ dom Ξ → h u ∈ dom Ξq → ech u ∈ Cp → Ξq !! h u = gren h Ξ !! h u) as HqC.
    { intros u Hu _ Hc. rewrite hforget_lookup_ifc; [done|]. by apply notD. }
    assert (∀ u u', u ∈ dom Ξ → ech u' ∈ Cp → h u = h u' → u = u') as Hinj2.
    { intros u u' Hu Hu' E. apply hinj; [by apply HPh; left|by apply HPh; right|done]. }
    split.
    - apply HT.
    - intros o' t en E. destruct (HqL o' _ E) as (u & he0 & -> & Hu & Et & _). simpl in Et. destruct he0 as [t0 en0]. simpl in Et. subst t0.
      destruct (hk_thread Hk0 u t en0 Hu) as [e He]. simpl in He.
      destruct (mrel_lookup R M M' t e Hr He) as (e' & He' & _). by eexists.
    - intros o' Ho' [he E]%elem_of_dom. destruct (HqL o' _ E) as (u & he0 & -> & Hu & _ & _ & _ & _ & Hl).
      destruct (decide (ech (h u) ∈ D)) as [HD|ND].
      + destruct (HresD (h u) HD) as (u1 & u2 & S & x & S' & E1 & E2 & L1 & L2).
        destruct (HΣΞ _ _ _ L2) as (t2 & fm2 & F2).
        assert (gren h Ξ !! edual (h u) = Some (t2, ((S', x‾), fm2))) as G2 by (rewrite E2; by apply gren_lookup).
        assert (gren h Ξ !! h u = Some he0) as G1 by (by apply gren_lookup).
        pose proof (hpaired_q N HN (ech (h u)) HD (h u) _ _ eq_refl G1 G2) as Hp.
        assert (¬ idle S') as Hl'.
        { intros A. apply (Hl HD). destruct Hp as [Hp|[? _]]; [|done]. apply (mpair_idle _ _ Hp). done. }
        apply elem_of_dom. rewrite lookup_hforget, G2. simpl. rewrite decide_True by (by rewrite ech_edual).
        rewrite decide_False by done. by eexists.
      + destruct (Hres (h u) Ho' ND) as (u' & Eu & Hu'). rewrite <-(Hinj2 u u' (elem_of_dom_2 _ _ _ Hu) Hu' Eu) in Hu'.
        pose proof (hk_restr Hk0 u Hu' (elem_of_dom_2 _ _ _ Hu)) as Hd1. apply elem_of_dom in Hd1 as [he1 E1].
        apply elem_of_dom. rewrite hforget_lookup_ifc by (by rewrite ech_edual). rewrite <-Hd. exists he1. by apply gren_lookup.
    - intros o' t S x fm Ho' E. destruct (decide (ech o' ∈ D)) as [HD|ND]; [exact (hforget_shape D _ o' t S x fm HD E)|].
      destruct (HqL o' _ E) as (u & he0 & -> & Hu & _ & _ & _ & Heq & _). rewrite (Heq ND) in Hu.
      destruct (Hres (h u) Ho' ND) as (u' & Eu & Hu'). rewrite <-(Hinj2 u u' (elem_of_dom_2 _ _ _ Hu) Hu' Eu) in Hu'.
      exact (hk_shape Hk0 u t S x fm Hu' Hu).
    - intros o' t t' S x S' x' fm fm' Ho' E1 E2.
      destruct (HqL o' _ E1) as (u & he1 & -> & Hu & _ & P1 & _ & _ & _).
      destruct (HqL _ _ E2) as (u2 & he2 & Eu2 & Hu2 & _ & P2 & _ & _ & _). simpl in P1, P2.
      destruct (decide (ech (h u) ∈ D)) as [HD|ND].
      + destruct (HresD (h u) HD) as (u1 & u3 & S0 & x0 & S0' & E3 & E4 & L1 & L2).
        destruct (HΣΞ _ _ _ L1) as (t1 & fm1 & F1). destruct (HΣΞ _ _ _ L2) as (t3 & fm3 & F3).
        assert (u = u1) as -> by (apply hinj; [by apply HPh; left; eapply elem_of_dom_2|by apply HPh; left; eapply elem_of_dom_2|done]).
        assert (u2 = u3) as -> by (apply hinj; [by apply HPh; left; eapply elem_of_dom_2|by apply HPh; left; eapply elem_of_dom_2|by rewrite <-Eu2, E4]).
        rewrite F1 in Hu. rewrite F3 in Hu2. injection Hu as <-. injection Hu2 as <-. simpl in P1, P2. by subst.
      + destruct (Hres (h u) Ho' ND) as (u' & Eu & Hu'). rewrite <-(Hinj2 u u' (elem_of_dom_2 _ _ _ Hu) Hu' Eu) in Hu'.
        rewrite hforget_lookup_ifc in E1 by done. rewrite hforget_lookup_ifc in E2 by (by rewrite ech_edual).
        apply Hback in E1; [|by eapply elem_of_dom_2]. rewrite <-Hd in E2.
        apply Hback in E2; [|by apply (hk_restr Hk0); [|eapply elem_of_dom_2]].
        exact (hk_dual Hk0 u t t' S x S' x' fm fm' Hu' E1 E2).
    - simpl. rewrite EΣq0. intros o' Ho' Ho''. apply elem_of_dom in Ho' as [v1 V1], Ho'' as [v2 V2].
      destruct (lookupq_inv _ _ V1) as (u1 & -> & L1 & N1). destruct (lookupq_inv _ _ V2) as (u2 & E2 & L2 & _).
      destruct (hpart u1 u2) as [Eu|Eu]; [left; by eapply elem_of_dom_2|left; by eapply elem_of_dom_2|done| |done].
      subst u2. by apply (Hpf u1); eapply elem_of_dom_2.
    - intros o' en E. unfold hview in E. rewrite lookup_fmap in E. destruct (Ξq !! o') as [he|] eqn:F; [|done].
      injection E as <-. destruct (HqL o' _ F) as (u & he0 & -> & Hu & _ & _ & Ef & _). rewrite <-Ef.
      apply (hk_cap Hk0 u he0.2). by rewrite lookup_hview, Hu.
    - intros o' en en' Ho' E1 E2. unfold hview in E1, E2. rewrite lookup_fmap in E1, E2.
      destruct (Ξq !! o') as [he|] eqn:F1; [|done]. destruct (Ξq !! edual o') as [he'|] eqn:F2; [|done].
      injection E1 as <-. injection E2 as <-. exact (htsum_q N HN o' he he' F1 F2).
    - intros s o' Hw Hpre. destruct (waits_back s o' Hw) as (o & Hwo & Ro).
      pose proof Hwo as (e & σ & f & He & Hst & Ho). simpl in He.
      assert (slink σ ∨ ¬ slink σ) as [Hl|Hl] by (destruct σ; simpl; tauto).
      + destruct σ as [| | | | |os]; try done.
        assert (link_at (Cq, M') s) as Hlq by (apply link_fwd; by exists e, os, f).
        destruct Hpre as [Hin|]; [|done].
        assert (o ∈ dom Ξ) as Hod.
        { destruct (decide (ech o ∈ Cp)) as [Hc|Hc].
          - apply elem_of_dom in Hin as [he Ein]. destruct (HqL o' _ Ein) as (u & he0 & -> & Hu & _).
            rewrite <-(Hinj2 u o (elem_of_dom_2 _ _ _ Hu) Hc); [by eapply elem_of_dom_2|].
            apply (hR o (h u) Ro). by right; right.
          - by apply (link_held N s e os f o HN He Hst Ho Hc). }
        destruct (hk_redex Hk0 s o Hwo (or_introl Hod)) as [en0 E0].
        rewrite (hR_held o o' Ro Hod) in Hin |- *. apply holds_hforget_r; [|done]. by apply holds_gren; [|exists en0].
      + pose proof (notlink_p s e σ f He Hst Hl) as Hnl.
        destruct (redex_q N s o HN Hwo Hnl) as (en & E & Eq). rewrite (hR_held o o' Ro (elem_of_dom_2 _ _ _ E)).
        by eexists.
    - intros s s' e' e1' f' f1' σ' σ1' o' Ho' Zs Zst Zo' Zs' Zst' Zo1'. simpl in Zs, Zs'.
      assert ((slink σ' ∨ slink σ1') ∨ ¬ (slink σ' ∨ slink σ1')) as [Hl|Hl] by (destruct σ', σ1'; simpl; tauto).
      { destruct Hl as [Hl|Hl]; [destruct σ'; try done; destruct σ1'; exact I|destruct σ1'; try done; destruct σ'; exact I]. }
      destruct (sess_back s o' e' σ' e1' Zs Zst Zo') as (u & e & σ & f & Ze & Zst0 & Zo & ZR & Zsk).
      destruct (sess_back s' (edual o') f' σ1' f1' Zs' Zst' Zo1') as (u' & e2 & σ1 & f2 & Ze2 & Zst2 & Zo2 & ZR2 & Zsk2).
      apply (lsame_fit σ σ1); [done|done|].
      assert (¬ slink σ) as Nl1 by (rewrite (lsame_link _ _ Zsk); tauto).
      assert (¬ slink σ1) as Nl2 by (rewrite (lsame_link _ _ Zsk2); tauto).
      destruct (hk_redex Hk0 s u ltac:(by exists e, σ, f) (or_intror (notlink_p s e σ f Ze Zst0 Nl1))) as [enu Zh].
      destruct (hk_redex Hk0 s' u' ltac:(by exists e2, σ1, f2) (or_intror (notlink_p s' e2 σ1 f2 Ze2 Zst2 Nl2))) as [enu' Zh'].
      rewrite (hR_held u o' ZR (elem_of_dom_2 _ _ _ Zh)) in Ho', ZR2.
      pose proof (hR_held u' (edual (h u)) ZR2 (elem_of_dom_2 _ _ _ Zh')) as Eu'.
      destruct (decide (ech (h u) ∈ D)) as [HD|ND].
      + assert (ech u ∉ Cp) as Nu by (intros Hp; by apply (notD u Hp)).
        assert (ech u' ∉ Cp) as Nu' by (intros Hp; apply (notD u' Hp); by rewrite <-Eu', ech_edual).
        pose proof HC as (_ & _ & _ & HS).
        pose proof (ifc_kind _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HS Ze Zst0 Zo Nu ltac:(by rewrite lookup_hview, Zh)) as K1.
        pose proof (ifc_kind _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HS Ze2 Zst2 Zo2 Nu' ltac:(by rewrite lookup_hview, Zh')) as K2.
        destruct (mpairi_live _ _ (HzN N HN u u' _ _ HD (eq_sym Eu') Zh Zh') (skind_live _ _ K1 Nl1)) as [_ Hss].
        exact (skind_fit σ σ1 _ _ K1 K2 Hss).
      + destruct (hpair_restr u u' (elem_of_dom_2 _ _ _ Zh) (elem_of_dom_2 _ _ _ Zh') (eq_sym Eu') ND) as [-> Hc0].
        exact (hk_fit Hk0 s s' e f e2 f2 σ σ1 u Hc0 Ze Zst0 Zo Ze2 Zst2 Zo2).
    - intros o' t en ZE Zid. destruct (HqL o' _ ZE) as (u & he0 & -> & Zu & Et & _ & _ & Heq & Hl).
      assert (¬ idle he0.2.1.1) as Zid0.
      { destruct (decide (ech (h u) ∈ D)) as [HD|ND]; [by apply Hl|by rewrite (Heq ND)]. }
      destruct he0 as [t0 en0]. simpl in Et, Zid0. subst t0.
      destruct (hk_busy Hk0 u t en0 Zu Zid0) as (e & α & f & Ze & Zst). simpl in Ze.
      destruct (mrel_lookup R M M' t e Hr Ze) as (e' & Ze' & Zc).
      destruct (crel_busy R e e' α f Zc Zst) as (α' & f' & Zst'). by exists e', α', f'.
  Qed.

  (** hready of q. *)
  Local Lemma hready_q N : cm = Some N → ¬ pirred p → hready W1 (Cq, M') Ξq.
  Proof.
    intros HN Hnp. pose proof (HokN N HN) as Hk0. pose proof HkΞ as KΞ.
    pose proof HC as (_ & Hrdy & _). destruct (Hrdy Hnp) as [_ Hhr]. rewrite HN in Hhr. simpl in Hhr.
    intros s o' Hw Nl e' en E Ne Hid. destruct (waits_back s o' Hw) as (o & Hwo & Ro).
    assert (¬ link_at (Cp, M) s) as Hnl by (intros Hl; by apply Nl, link_fwd).
    destruct (redex_q N s o HN Hwo Hnl) as (eno & Eo & Eqo).
    rewrite (hR_held o o' Ro (elem_of_dom_2 _ _ _ Eo)) in Ne |- *.
    destruct (HqL e' _ E) as (u & he0 & -> & Hu & Et & Pt & _ & Heq & Hl). simpl in Et, Pt.
    assert (¬ idle he0.2.1.1) as Hid0.
    { destruct (decide (ech (h u) ∈ D)) as [HD|ND]; [by apply Hl|by rewrite (Heq ND)]. }
    destruct he0 as [t0 en0]. simpl in Et, Pt, Hid0. subst t0.
    assert (hpt Ξq (h o) = hpt Ξ o) as -> by (unfold hpt; by rewrite Eqo, Eo).
    rewrite <-Pt. apply (Hhr s o Hwo Hnl u en0 Hu); [by intros ->|done].
  Qed.

  (** The clauses of q. *)
  (** The successor of p after a discard: its interface Σ1 has ends of
      Σ and ends of channels of Cp that it releases. *)
  Local Lemma qfuse_dis Σ1 (C1 C2 : gset chan) M0 M0' :
    (∀ o, o ∈ dom Σ1 → o ∈ dom Σ ∨ (ech o ∈ Cp ∧ ech o ∉ C1)) → C1 ⊆ Cp → pfree Σ1 →
    (∀ o, o ∈ dom Σ → ech (h o) ∈ D → Σ1 !! o = Σ !! o) → mrel R M0 M0' → C2 = set_map (gch h) C1 ∪ D →
    qfuse h D Σ1 (C1, M0) (C2, M0') ∧ fside D Σ1 T (C1, soup M0).
  Proof.
    intros HdΣ HC' Hpf1 Hag Hr0 ->.
    assert (∀ o, o ∈ dom Σ1 → pheld Σ p o) as HΣp.
    { intros o Ho. destruct (HdΣ o Ho) as [A1|[A1 _]]; [by left|by right]. }
    assert (kinj h Σ1) as Hk1 by (apply (kinj_of_inj h (pheld Σ p)); [exact hinj|exact HΣp]).
    assert (∀ o, pheld Σ1 (C1, soup M0) o → pheld Σ p o) as Hph.
    { intros o [Ho|Ho]; [by apply HΣp|right; simpl in Ho; set_solver]. }
    split; [split_and!|].
    - destruct Hok as (A1 & A2 & A3 & A4 & A5). split_and!; [done| | |set_solver|].
      + intros o1 o2 H1 H2. apply A2; by apply Hph.
      + intros o1 o2 H1 H2. apply A3; by apply Hph.
      + intros o Ho. destruct (A5 o Ho) as (S & x & S' & K1 & K2 & Hs'). exists S, x, S'.
        destruct (kren_lookup_inv _ _ _ _ K1) as (u & -> & Hu).
        destruct (kren_lookup_inv _ _ _ _ K2) as (w & Ew & Hw).
        split_and!; [|rewrite Ew|done]; apply kren_lookup; try done.
        * rewrite Hag; [done|by eapply elem_of_dom_2|done].
        * rewrite Hag; [done|by eapply elem_of_dom_2|by rewrite <-Ew, ech_edual].
    - done.
    - apply (mrel_mono_in R); [|done]. intros e0 o o' _ _ Hoo' Ho. apply Hoo'.
      destruct Ho as [Ho|[Ho|Ho]].
      + destruct (HdΣ o Ho) as [A1|[A1 _]]; [by left|right; by right].
      + destruct (HdΣ _ Ho) as [A1|[A1 _]]; [right; by left|right; right; by rewrite ech_edual in A1].
      + right; right. simpl in Ho. set_solver.
    - split.
      + simpl. intros c Hc Hc'. apply chans_of_elem in Hc' as (o & Ho & <-).
        destruct (HdΣ o Ho) as [A1|[_ A1]]; [|by apply A1].
        apply (HC1 (ech o)); [set_solver|by apply elem_of_chans_of].
      + split; [apply HT|done].
  Qed.

  Local Lemma dis_transfer c Ξ' Σ1 (C1 : gset chan) M0 M0' :
    mproj (hifc C1 Ξ') = Σ1 → (∀ o, o ∈ dom Σ1 → o ∈ dom Σ ∨ (ech o ∈ Cp ∧ ech o ∉ C1)) → C1 ⊆ Cp → pfree Σ1 →
    (∀ o, o ∈ dom Σ → ech (h o) ∈ D → Σ1 !! o = Σ !! o) → mrel R M0 M0' →
    mat_cost_P n c (Pm κ cm) Xs W1 Ξ' T (C1, M0) → (∀ N, cm = Some N → hshD h D Ξ Ξ') →
    mproj (hifc (set_map (gch h) C1 ∪ D) (hforget D (gren h Ξ'))) = sdrop D (kren h Σ1) ∧
    mat_cost_P n c (Pm κ cm) Xt W1 (hforget D (gren h Ξ')) T (set_map (gch h) C1 ∪ D, M0').
  Proof.
    intros EΞ' H1 H2 Hp1 H3 Hr0 A Hsh.
    destruct (qfuse_dis Σ1 C1 (set_map (gch h) C1 ∪ D) M0 M0') as [Hf' Hs']; [done|done|done|done|done|done|].
    split.
    - rewrite hifc_hforget by apply union_subseteq_r. rewrite (mproj_hifc_fused h D (C1, M0) Ξ' (set_map (gch h) C1 ∪ D)); [simpl; by rewrite EΞ'|simpl; rewrite EΞ'; by destruct Hf'|done].
    - eapply (at_cost_transfer κ cm n Xs Xt _ _ Ξ' _ _ _ h D); [done|done| | | |apply hcrel_refl|exact A].
      + simpl. by rewrite EΞ'.
      + simpl. by rewrite EΞ'.
      + apply hfz_of. intros N HN. apply (hdpairs_shD h D Ξ); [exact (Hsh N HN)|exact (HzN N HN)].
  Qed.

  (** Q-Discard of q: a discard of p, renamed. A restricted end of p, a
      free end, or one end of a fused pair, whose channel q releases. *)
  Local Lemma fus_discard i o q' : istep (Cq, M') (EvSolo i (LDiscard o) PickNone) q' →
    mq_discard κ cm n (Pm κ cm) Xt W1 Ξq T (Cq, M') i o q'.
  Proof.
    intros Hst.
    assert (∃ e' e1', M' !! i = Some e' ∧ tstep e' (LDiscard o) e1' ∧ q' = (Cq ∖ {[ech o]}, <[i := e1']> M'))
      as (e' & e1' & Hi & Hs' & ->).
    { remember (EvSolo i (LDiscard o) PickNone) as ev eqn:Eev. remember (Cq, M') as qc eqn:Eqc.
      destruct Hst as [C0 M0 i0 α e0 e0' H0 H1 H2| | | | | | | |C0 M0 i0 e0 o0 e0' H0 H1]; try discriminate.
      - injection Eev as -> ->. destruct H2 as [E|E]; discriminate E.
      - injection Eev as -> ->. injection Eqc as -> ->. eauto 10. }
    destruct (mrel_lookup_r R M M' i e' Hr Hi) as (e & He & Hc).
    destruct (thread_back R e e' _ e1' Hc Hs') as (a & a' & Ha & Ha' & Har & Ho').
    destruct a' as [| | | | | | | | | |o0]; simpl in Ho'; try done. subst o0.
    destruct a as [| | | | | | | | | |b]; simpl in Har; try done.
    destruct (thread_fwd R e e' (ADiscard b) (LDiscard b) (LDiscard o) e1' Hc Ha) as (e1 & Hs1 & Hc1); [done|done|done|].
    assert (istep (Cp, M) (EvSolo i (LDiscard b) PickNone) (Cp ∖ {[ech b]}, <[i := e1]> M)) as Hstp by (by eapply p_act_discard).
    pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H8).
    destruct (H8 _ _ _ Hstp) as (A0 & Ξ' & Hdi & Hcn & A).
    cbn [fst snd] in A0, Hdi, Hcn, A.
    assert (hd b) as Hdb.
    { destruct A0 as [A0|(S0 & x & fm & Lb & _)]; [right; by right|left]. rewrite dom_mproj. by eapply elem_of_dom_2. }
    assert (o = h b) as -> by (by apply hR).
    assert (mrel R (<[i := e1]> M) (<[i := e1']> M')) as Hr1 by (apply mrel_insert; [apply Hr|done]).
    unfold mq_discard. cbn [fst snd].
    destruct (decide (ech b ∈ Cp)) as [Hb|Nb].
    - (* a restricted end of p *)
      assert (b ∉ dom Σ ∧ edual b ∉ dom Σ) as [NbΣ NbΣ'].
      { split; intros Hd'; apply (HC1 (ech b) Hb); [by apply elem_of_chans_of|].
        rewrite <-(ech_edual b). by apply elem_of_chans_of. }
      pose proof (notD b Hb) as ND. pose proof (Hfwd b Hb) as Hq.
      destruct Hdi as (Σo & Hdo & _ & Hidl & EΣ').
      rewrite (delete_id Σ b) in EΣ' by (by apply not_elem_of_dom).
      assert (∀ u, u ∈ dom Σo → u = edual b) as HΣo by set_solver.
      assert (∀ N, cm = Some N → hshD h D Ξ Ξ') as Hsh.
      { intros N HN. rewrite HN in Hcn. destruct Hcn as (Ξ0 & (Ξo & Dxo & _ & _ & ->) & Hg). cbn [cghost cpost] in Hg.
        refine (hshD_hghost h D _ Ξ _ Ξ' _ _ Hg); [intros k Hk'; apply notD; set_solver|].
        intros k he' Ek HD'. apply lookup_union_Some_raw in Ek as [Ek|[_ Ek]].
        - exfalso. apply elem_of_dom_2 in Ek. assert (k = edual b) as -> by set_solver.
          apply ND. by rewrite Hd, ech_edual in HD'.
        - exists he'. split_and!; [|done|done]. rewrite (decide_True _ _ Hb) in Ek.
          apply lookup_delete_Some in Ek as [_ Ek]. by apply lookup_delete_Some in Ek as [_ Ek]. }
      assert (kinj h (Σo ∪ Σ)) as KU.
      { apply (kinj_of_inj h (pheld Σ p)); [exact hinj|]. intros u Hu. rewrite dom_union_L in Hu.
        apply elem_of_union in Hu as [Hu|Hu]; [right; cbn [fst]; rewrite (HΣo u Hu), ech_edual; done|by left]. }
      assert (kinj h Σo) as KΣo by (apply (kinj_sub h (Σo ∪ Σ)); [rewrite dom_union_L; set_solver|done]).
      destruct (dis_transfer (c_link κ) Ξ' (Σo ∪ Σ) (Cp ∖ {[ech b]}) (<[i := e1]> M) (<[i := e1']> M')) as [Eq' A']; try done.
      { intros u Hu. rewrite dom_union_L in Hu. apply elem_of_union in Hu as [Hu|Hu]; [right|by left].
        rewrite (HΣo u Hu), ech_edual. set_solver. }
      { set_solver. }
      { intros u Hu Hu'. rewrite dom_union_L in Hu, Hu'. apply elem_of_union in Hu as [Hu|Hu].
        - rewrite (HΣo u Hu), edual_edual in Hu'. apply elem_of_union in Hu' as [Hu'|Hu']; [|by apply NbΣ].
          apply (edual_ne b). symmetry. by apply HΣo.
        - apply elem_of_union in Hu' as [Hu'|Hu']; [|by apply (Hpf u)].
          apply HΣo, edual_inj in Hu' as ->. by apply NbΣ. }
      { intros u Hu _. apply lookup_union_r. apply not_elem_of_dom. intros Hu'.
        rewrite (HΣo u Hu') in Hu. by apply NbΣ'. }
      rewrite (gch_minus (ech b) Hb), <-gch_ech in Eq', A'.
      split; [by left|].
      exists (hforget D (gren h Ξ')). split_and!.
      + exists (kren h Σo). split_and!.
        * intros k Hk'. apply elem_of_dom in Hk' as [v Hv]. destruct (kren_lookup_inv _ _ _ _ Hv) as (u & -> & Hu).
          rewrite (HΣo u (elem_of_dom_2 _ _ _ Hu)), Hd. set_solver.
        * intros Nq. exfalso. by apply Nq.
        * intros k y Hy. destruct (kren_lookup_inv _ _ _ _ Hy) as (u & -> & Hu). exact (Hidl u y Hu).
        * rewrite Eq', EΣq0.
          rewrite (delete_id Σq (h b)).
          2:{ apply not_elem_of_dom. intros Hd'. apply (HCq (ech (h b))); [done|by apply elem_of_chans_of]. }
          apply map_eq. intros k. apply option_eq. intros v. rewrite sdrop_lookup, (kren_iff (Σo ∪ Σ)) by done. split.
          -- intros [(u & -> & Lu) Nu]. apply lookup_union_Some_raw in Lu as [Lu|[Lu0 Lu]].
             ++ apply lookup_union_Some_l. by apply kren_lookup.
             ++ apply lookup_union_Some_raw. right. split.
                ** apply eq_None_not_Some. intros [w Hw]. destruct (kren_lookup_inv _ _ _ _ Hw) as (u' & Eu & Hu').
                   assert (u' = u) as ->.
                   { apply hinj; [|left; by eapply elem_of_dom_2|by rewrite Eu].
                     right. cbn [fst]. rewrite (HΣo u' (elem_of_dom_2 _ _ _ Hu')), ech_edual. done. }
                   by rewrite Hu' in Lu0.
                ** apply sdrop_lookup. split; [apply kren_lookup; [apply Hk|done]|done].
          -- intros Hv. apply lookup_union_Some_raw in Hv as [Hv|[Hv0 Hv]].
             ++ destruct (kren_lookup_inv _ _ _ _ Hv) as (u & -> & Hu). split; [exists u; split; [done|by apply lookup_union_Some_l]|].
                rewrite (HΣo u (elem_of_dom_2 _ _ _ Hu)), Hd, ech_edual. done.
             ++ apply sdrop_lookup in Hv as [Hv Nv]. destruct (kren_lookup_inv _ _ _ _ Hv) as (u & -> & Hu).
                split; [|done]. exists u. split; [done|]. rewrite lookup_union_r; [done|].
                apply not_elem_of_dom. intros Hu'. rewrite (HΣo u Hu') in Hu. apply NbΣ'. by eapply elem_of_dom_2.
      + revert Hcn. apply cnt_map. intros N Hnx.
        apply (hnext_fdiscard Cp Cq D h i b Ξ Ξ' (pheld Σ p) hinj HPh Hd Hchp HCpq HDc ND (or_intror Hb)); [|exact Hnx].
        split; [intros _; done|intros _; done].
      + exact A'.
    - assert (b ∈ dom Σ) as HbΣ.
      { destruct A0 as [A0|(S0 & x & fm & Lb & _)]; [done|]. rewrite dom_mproj. by eapply elem_of_dom_2. }
      assert (Cp ∖ {[ech b]} = Cp) as ECp by set_solver.
      rewrite ECp in A. destruct Hdi as (Σo & _ & Hno & _ & EΣ'). rewrite ECp, (Hno Nb), (left_id_L ∅ (∪)) in EΣ'.
      assert (∀ N, cm = Some N → hshD h D Ξ Ξ') as Hsh.
      { intros N HN. rewrite HN in Hcn. destruct Hcn as (Ξ0 & (Ξo & _ & Eo & _ & ->) & Hg). cbn [cghost cpost] in Hg.
        rewrite (Eo Nb), (decide_False _ _ Nb), (left_id_L ∅ (∪)) in Hg.
        refine (hshD_hghost h D _ Ξ _ Ξ' _ _ Hg); [intros k Hk'; apply notD; set_solver|]. apply hshD_sub, delete_subseteq. }
      destruct (decide (ech (h b) ∈ D)) as [HD|ND].
      + (* one end of a fused pair: q releases its channel *)
        destruct A0 as [A0|(S0 & x & fm & Lb & Hid)]; [exfalso; by apply Nb|].
        assert (Σ !! b = Some (S0, x)) as LbΣ by (apply lookup_mproj_Some; eauto).
        pose proof Lb as Lb0. apply lookup_hifc_Some in Lb0 as [_ [t LbΞ]].
        destruct (Hdp (h b) HD) as (B1 & u & B2 & K1 & K2 & HsB).
        apply (kren_lookup_held h Σ b) in K1; [|apply Hk|done]. rewrite LbΣ in K1. injection K1 as <- <-.
        destruct (kren_lookup_inv _ _ _ _ K2) as (b' & Eb' & Lb').
        assert (idle B2) as Hid2 by (by apply (idle_sdual _ _ HsB)).
        assert (b' ∈ dom Σ) as Hb'Σ by (by eapply elem_of_dom_2).
        assert (b' ∈ dom Ξ) as Hb'Ξ by (rewrite dom_mproj in Hb'Σ; by apply dom_hifc in Hb'Σ as [_ ?]).
        set (D' := D ∖ {[ech (h b)]}).
        assert (∀ w, pheld Σ p w → ech (h w) = ech (h b) → w = b ∨ w = b') as Hon.
        { intros w Hw E. apply ech_eq in E as [E|E].
          - left. symmetry. apply hinj; [by left|done|done].
          - right. apply hinj; [done|by left|by rewrite <-Eb', E, edual_edual]. }
        assert (∀ w, w ∈ dom (delete b Σ) ↔ w ∈ dom Σ ∧ w ≠ b) as DΣ2 by (intros w; rewrite dom_delete_L; set_solver).
        assert (kinj h (delete b Σ)) as K2' by (apply (kinj_sub h Σ); [rewrite dom_delete_L; set_solver|apply Hk]).
        assert (qfuse h D' (delete b Σ) (Cp, <[i := e1]> M) (Cq ∖ {[ech (h b)]}, <[i := e1']> M')) as Gf.
        { split_and!.
          - apply fuse_ok_sub.
            + rewrite dom_delete_L. set_solver.
            + done.
            + unfold D'. set_solver.
            + intros o1 o2 B1 B2' HD1 E. right. unfold D'. apply elem_of_difference. split; [done|].
              rewrite elem_of_singleton. intros E1.
              assert (pheld Σ p o1) as P1 by (destruct B1 as [B1|B1]; [left; by apply DΣ2 in B1 as [? _]|by right]).
              assert (pheld Σ p o2) as P2 by (destruct B2' as [B2'|B2']; [left; by apply DΣ2 in B2' as [? _]|by right]).
              destruct (Hon o1 P1 E1) as [->| ->].
              * destruct B1 as [B1|B1]; [apply DΣ2 in B1 as [_ B1]; by apply B1|by apply Nb].
              * assert (o2 = b) as -> by (apply hinj; [done|by left|by rewrite E, <-Eb', edual_edual]).
                destruct B2' as [B2'|B2']; [apply DΣ2 in B2' as [_ B2']; by apply B2'|by apply Nb].
            + intros w Hw. assert (ech w ∈ D ∧ ech w ≠ ech (h b)) as [HwD Hwb] by (unfold D' in Hw; set_solver).
              destruct (Hdp w HwD) as (T1 & z & T2 & K3 & K4 & Hs3). exists T1, z, T2.
              assert (∀ o'' v, kren h Σ !! o'' = Some v → ech o'' = ech w → kren h (delete b Σ) !! o'' = Some v) as Hmv.
              { intros o'' v Av Eo. destruct (kren_lookup_inv _ _ _ _ Av) as (u' & -> & Au).
                assert (b ≠ u') as N1 by (intros <-; apply Hwb; by rewrite <-Eo).
                apply kren_lookup; [done|by rewrite lookup_delete_ne]. }
              split_and!; [by apply Hmv|apply Hmv; [done|by rewrite ech_edual]|done].
          - simpl. rewrite Eq1. unfold D'.
            assert (ech (h b) ∉ (set_map (gch h) Cp : gset chan)) as Nbg by (intros A1; by apply (HDc (ech (h b)))).
            apply set_eq. intros c. rewrite !elem_of_difference, !elem_of_union, !elem_of_difference, elem_of_singleton.
            split; [intros [[A1|A1] N]; [by left|by right]|intros [A1|[A1 N]]; [split; [by left|intros ->; done]|split; [by right|done]]].
          - apply (mrel_mono_in R); [|exact Hr1]. intros e0 w w' _ _ Hww Hw. apply Hww.
            destruct Hw as [Hw|[Hw|Hw]]; [left; by apply DΣ2 in Hw as [? _]|right; left; by apply DΣ2 in Hw as [? _]|right; by right]. }
        assert (fside D' (delete b Σ) T (Cp, soup (<[i := e1]> M))) as Fs2.
        { split.
          - intros c Hc0 Hc'. apply (HC1 c Hc0). apply chans_of_elem in Hc' as (w & Hw & <-). apply elem_of_chans_of.
            by apply DΣ2 in Hw as [? _].
          - split; [apply HT|]. intros w Hw Hw'. apply DΣ2 in Hw as [Hw _]. apply DΣ2 in Hw' as [Hw' _]. by apply (Hpf w). }
        assert (∀ N, cm = Some N → hdpairs h D' Ξ') as HzD'.
        { intros N HN w w' he he' HwD Ew F1 F2. apply (hdpairs_shD h D Ξ Ξ' (Hsh N HN) (HzN N HN) w w' he he'); [|done|done|done].
          unfold D' in HwD. set_solver. }
        assert (mat_cost_P n (c_link κ) (Pm κ cm) Xt W1 (hforget D' (gren h Ξ')) T (Cq ∖ {[ech (h b)]}, <[i := e1']> M')) as A'.
        { eapply (at_cost_transfer κ cm n Xs Xt _ _ Ξ' _ _ _ h D'); [done|done| | | |apply hcrel_refl|exact A].
          - simpl. rewrite EΣ'. exact Fs2.
          - simpl. rewrite EΣ'. exact Gf.
          - apply hfz_of. exact HzD'. }
        assert (mproj (hifc (Cq ∖ {[ech (h b)]}) (hforget D' (gren h Ξ'))) = sdrop D' (kren h (delete b Σ))) as Eq'.
        { rewrite hifc_hforget by (destruct Gf as (_ & E & _); simpl in E; rewrite E; apply union_subseteq_r).
          rewrite (mproj_hifc_fused h D' (Cp, <[i := e1]> M) Ξ'); [|simpl; rewrite EΣ'; by destruct Gf|simpl; by destruct Gf as (_ & ? & _)].
          simpl. by rewrite EΣ'. }
        split; [left; pose proof HDq as HDq0; set_solver|].
        exists (hforget D' (gren h Ξ')). split_and!.
        * exists {[edual (h b) := (B2, x‾)]}. split_and!.
          -- by rewrite dom_singleton_L.
          -- intros Nq. exfalso. apply Nq. pose proof HDq as HDq0. set_solver.
          -- intros k y Hy. apply lookup_singleton_Some in Hy as [_ <-]. exact Hid2.
          -- rewrite Eq', EΣq0. rewrite kren_delete by (done || apply Hk).
             apply map_eq. intros k. apply option_eq. intros v.
             rewrite sdrop_lookup, lookup_union_Some_raw, lookup_singleton_Some, lookup_singleton_None, !lookup_delete_Some, sdrop_lookup.
             split.
             ++ intros [[Nk Kk] Nk']. destruct (decide (k = edual (h b))) as [->|Nke].
                ** left. split; [done|]. congruence.
                ** right. split; [intros E; congruence|]. split; [done|]. split; [done|].
                   intros HkD. apply Nk'. unfold D'. apply elem_of_difference. split; [done|].
                   rewrite elem_of_singleton. intros E. apply ech_eq in E as [E|E]; [by apply Nk|].
                   apply Nke. rewrite E. by rewrite edual_edual.
             ++ intros [[Ek <-]|[Nke [Nk [Kk NkD]]]].
                ** subst k. split; [split; [|exact K2]|].
                   --- intros E. apply (edual_ne (h b)). by rewrite <-E.
                   --- unfold D'. rewrite ech_edual. set_solver.
                ** split; [done|]. unfold D'. set_solver.
        * destruct (cm_cases cm) as [Hcm|[N HN]]; [rewrite Hcm; exact I|].
          rewrite HN in Hcn |- *. cbn [cnt] in Hcn |- *.
          destruct Hcn as (Ξ0 & (Ξo & _ & Eo & _ & ->) & Hg).
          rewrite (Eo Nb), (decide_False _ _ Nb), (left_id_L ∅ (∪)) in Hg.
          assert (b ∈ dom Ξ) as HbΞ by (by eapply elem_of_dom_2).
          exists (hforget D' (gren h (delete b Ξ))). split.
          -- exists (filter (λ kv : cend * hentry, kv.1 = edual (h b)) (gren h Ξ)). split_and!.
             ++ intros k Hk'. apply elem_of_dom in Hk' as [he Hk']. apply map_lookup_filter_Some in Hk' as [_ Ek].
                simpl in Ek. subst k. set_solver.
             ++ intros Nq. exfalso. apply Nq. pose proof HDq as HDq0. set_solver.
             ++ intros k he Hk'. apply map_lookup_filter_Some in Hk' as [Hk' Ek]. simpl in Ek. subst k.
                rewrite Eb' in Hk'. apply (gren_lookup_held h Ξ) in Hk'; [|apply HkΞ|done].
                destruct (HzN N HN b b' _ he HD (eq_sym Eb') LbΞ Hk') as [Hp|[_ I2]]; [|done].
                exact (proj1 (mpair_idle _ _ Hp) Hid).
             ++ assert (ech (h b) ∈ Cq) as HbCq by (pose proof HDq as HDq0; set_solver).
                rewrite (decide_True _ _ HbCq).
                rewrite gren_delete by (apply HkΞ || done). unfold D'. by apply hforget_release_q.
          -- cbn [cghost cpost] in Hg |- *.
             apply (hghost_fuse (Cp ∖ {[ech b]}) _ D' h _ Ξ' (pheld Σ p)); [exact hinj| |exact Hd| | | |exact Hg].
             ++ intros w [Hw|Hw]; apply HPh; [left; rewrite dom_delete_L in Hw; set_solver|right; set_solver].
             ++ intros w c Hw Hc0 E. apply (Hchp w c); [done|set_solver|done].
             ++ intros c Hc0. apply elem_of_difference in Hc0 as [Hc0 _]. apply elem_of_difference.
                split; [by apply HCpq|]. rewrite elem_of_singleton. intros E.
                apply (HDc (ech (h b)) HD). rewrite <-E. by apply elem_of_map_2.
             ++ intros c HcD Hc0. apply elem_of_map in Hc0 as (c0 & -> & Hc0).
                apply (HDc (gch h c0)); [unfold D' in HcD; set_solver|apply elem_of_map_2; set_solver].
        * exact A'.
      + (* a free end of p and of q *)
        assert (ech (h b) ∉ Cq) as Nq.
        { intros Hq. rewrite Eq1 in Hq. apply elem_of_union in Hq as [Hq|Hq]; [|done].
          apply elem_of_map in Hq as (c & Ec & Hc0). apply Nb. by rewrite (hd_chan b c Hdb Hc0 Ec). }
        assert (Cq ∖ {[ech (h b)]} = Cq) as ECq by set_solver.
        rewrite ECq.
        destruct (off_transfer (c_link κ) Ξ' (delete b Σ) Cp (<[i := e1]> M) (<[i := e1']> M')) as [Eq' A']; try done.
        { rewrite dom_delete_L. set_solver. }
        { intros u Hu HD'. rewrite lookup_delete_ne; [done|]. by intros ->. }
        rewrite <-Eq1 in Eq', A'.
        split.
        * right. rewrite EΨq0. destruct A0 as [A0|(S0 & x & fm & Lb & Hid)]; [exfalso; by apply Nb|].
          exists S0, x, fm. split; [by apply lookupΨq|done].
        * exists (hforget D (gren h Ξ')). split_and!.
          -- exists ∅. split_and!; [rewrite dom_empty_L; apply empty_subseteq|done|intros ? ? Hk'; by rewrite lookup_empty in Hk'|].
             rewrite Eq', EΣq0, (left_id_L ∅ (∪)). by apply kren_sdrop_delete.
          -- revert Hcn. apply cnt_map. intros N Hnx.
             apply (hnext_fdiscard Cp Cq D h i b Ξ Ξ' (pheld Σ p) hinj HPh Hd Hchp HCpq HDc ND (or_introl HbΣ)); [tauto|exact Hnx].
          -- exact A'.
  Qed.

  Lemma mclauses_q : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) Xt W1 Ξq T (Cq, M').
  Proof.
    pose proof HC as (Hstop & Hrdy & _).
    assert (∀ o, offered_p Σ p o → ech (h o) ∉ D → offered_p Σq q (h o) ∨ ¬ stable_p q) as Hfo.
    { intros o Hoff ND'. destruct (offered_lift o Hoff) as (i & σ & pc' & Hst & Ho).
      apply (fwd_off i σ pc' o Hst Ho); [by destruct Hoff|done]. }
    assert (∀ i os pc', istep (Cp, M) (EvOffer i (SLink os)) pc' → link_p q ∨ ¬ stable_p q) as Hfl
      by (intros; by eapply fwd_link).
    assert (link_p p → stable_p q → link_p q) as Hll.
    { intros (os & p'' & Hps2) Sq. change (pstep (erase (Cp, M)) (PSess (SLink os)) p'') in Hps2.
      destruct (pstep_lift _ _ _ Hps2) as (ev & pc2 & Hst2 & Hl2 & _). destruct ev; try discriminate.
      injection Hl2 as ->. by destruct (Hfl _ _ _ Hst2). }
    assert (∀ i σ pc' o, istep (Cp, M) (EvOffer i σ) pc' → ssubj σ = Some o → stable_p q →
      (∀ o', offered_p Σq q o' → False) → (link_p q → False) → False) as Hcon.
    { intros i σ pc' o Hst Eo Sq Noq Nlq. pose proof (offer_held i σ pc' o Hst Eo) as HoΣ.
      assert (offered_p Σ p o) as Hoffo.
      { split; [done|]. exists σ, (erase pc'). split.
        - exists (Cp, M), (EvOffer i σ), pc'. split_and!; [done|done|done|done].
        - destruct σ; simpl in Eo; try discriminate; injection Eo as ->; simpl; set_solver. }
      destruct (decide (ech (h o) ∈ D)) as [HD|ND'].
      - assert (¬ pirred p) as Nip.
        { intros Hip. destruct Hoffo as [_ (σ' & p'' & Hps & _)]. by apply (Hip _ _ Hps). }
        destruct (Hrdy Nip) as [Hready _]. destruct (Hready (stable_pq Sq)) as [Hl|[_ HB]]; [by apply Nlq, Hll|].
        apply elem_of_dom in HoΣ as [[S0 y] Lo].
        destruct (chain' o S0 y HB Sq Lo Hoffo) as (o2 & S2 & y2 & Lo2 & Hoff2 & ND2 & _).
        destruct (Hfo o2 Hoff2 ND2); [by apply (Noq (h o2))|done].
      - destruct (Hfo o Hoffo ND'); [by apply (Noq (h o))|done]. }
    assert (pirred q → pirred p) as Hpirr.
    { intros Hiq π p' Hps. assert (stable_p q) as Sq by (intros p'' H; exact (Hiq PTau p'' H)).
      assert (∀ o, offered_p Σq q o → False) as Noq by (intros o [_ (σ & q' & Hq & _)]; exact (Hiq _ q' Hq)).
      assert (link_p q → False) as Nlq by (intros (os & q' & Hq); exact (Hiq _ q' Hq)).
      change (pstep (erase (Cp, M)) π p') in Hps. destruct (pstep_lift _ _ _ Hps) as (ev & pc' & Hst & Hl & _).
      destruct ev as [i α k|i j σ|i σ].
      - destruct (fwd_tau _ pc' Hst eq_refl) as (ev' & qc' & Hst' & Hτ'). by apply (not_stable_q ev' qc' Hst' Hτ').
      - destruct (fwd_tau _ pc' Hst eq_refl) as (ev' & qc' & Hst' & Hτ'). by apply (not_stable_q ev' qc' Hst' Hτ').
      - destruct σ as [o0 w0|o0 w0|o0|o0 k0|o0 k0|os]; try (by apply (Hcon i _ pc' o0 Hst eq_refl Sq Noq Nlq)).
        by destruct (Hfl i os pc' Hst). }
    unfold MPclauses, MPsteps. split_and!.
    - (* P-Stop *)
      intros Hiq. pose proof (Hpirr Hiq) as Hip. destruct (pirred_q Hip) as (EΞ0 & _ & Hrel).
      destruct (Hstop Hip) as (v & E & Ep & Hv & HE). destruct (Hrel v E Ep HE) as (v' & E' & Eq' & Hcv & HE').
      exists v', E'. split_and!; [first [exact Eq'|rewrite <-eraseq; exact Eq']| |done].
      assert (hforget D (gren h ∅) = ∅) as Ef by (rewrite gren_empty; apply map_eq; intros k; by rewrite lookup_hforget, !lookup_empty).
      rewrite EΞ0, Ef, hifc_empty. rewrite EΞ0, hifc_empty in Hv.
      rewrite <-(gren_empty (Y:=mentry) h). apply (Vm_crel κ cm _ _ _ _ v); [apply kinj_nil| |exact Hv].
      revert Hcv. apply crel_mono. intros o o' _ _ Hd0. by rewrite dom_empty_L in Hd0.
    - (* P-Ready *)
      intros Hniq. assert (¬ pirred p) as Hnip.
      { intros Hip. destruct (pirred_q Hip) as (_ & Hq & _). apply Hniq. first [exact Hq|rewrite <-eraseq; exact Hq]. }
      split.
      + simpl. rewrite EΣq0. intros Sq. destruct (Hrdy Hnip) as [Hready _].
        destruct (Hready (stable_pq Sq)) as [Hl|[HA HB]]; [left; by apply Hll|right].
        split.
        * destruct HA as [o [HoΣ Hex]]. apply elem_of_dom in HoΣ as [[S0 y] Lo].
          destruct (chain' o S0 y HB Sq Lo (conj (elem_of_dom_2 _ _ _ Lo) Hex)) as (o2 & S2 & y2 & Lo2 & Hoff2 & ND2 & _).
          destruct (Hfo o2 Hoff2 ND2) as [Hq|Hq]; [by exists (h o2)|done].
        * intros o' S x Lo' Noff Nid. destruct (lookupq_inv o' _ Lo') as (o & -> & Lo & ND').
          assert (¬ offered_p Σ p o) as Noffp by (intros Hoff; by destruct (Hfo o Hoff ND')).
          destruct (HB o S x Lo Noffp Nid) as (o1 & S1 & y1 & Hoff1 & Lo1 & Hlt1).
          destruct (chain' o1 S1 y1 HB Sq Lo1 Hoff1) as (o2 & S2 & y2 & Lo2 & Hoff2 & ND2 & Hle).
          destruct (Hfo o2 Hoff2 ND2) as [Hq|Hq]; [|done].
          exists (h o2), S2, y2. split_and!; [done|by apply lookupq|]. destruct Hle as [->|Hle]; [done|by eapply w_lt_trans].
      + apply cnt_of. intros N HN. by apply (hready_q N HN).
    - (* P-Held *)
      apply cnt_of. apply hok_q.
    - (* Q-Tau *)
      intros ev q' Hst Hτ Hnd. unfold mq_tau. intros Hpre. simpl in Hpre. rewrite EΣq0 in Hpre. exact (tau_clause ev q' Hst Hτ Hnd Hpre).
    - intros i o w q' Hst. destruct (offer_q i _ q' Hst) as (e' & e1' & Hi & Hs0 & Hsj & ->).
      apply (off_send i o w e' e1'); try done. simpl in Hsj. set_solver.
    - intros i o w q' Hst. destruct (offer_q i _ q' Hst) as (e' & e1' & Hi & Hs0 & Hsj & ->).
      apply (off_recv i o w e' e1'); try done. simpl in Hsj. set_solver.
    - intros i o q' Hst. destruct (offer_q i _ q' Hst) as (e' & e1' & Hi & Hs0 & Hsj & ->).
      apply (off_close i o e' e1'); try done. simpl in Hsj. set_solver.
    - intros i o b q' Hst. destruct (offer_q i _ q' Hst) as (e' & e1' & Hi & Hs0 & Hsj & ->).
      apply (off_sel i o b e' e1'); try done. simpl in Hsj. set_solver.
    - intros i o b q' Hst. destruct (offer_q i _ q' Hst) as (e' & e1' & Hi & Hs0 & Hsj & ->).
      apply (off_bra i o b e' e1'); try done. simpl in Hsj. set_solver.
    - intros i os q' Hst. destruct (offer_q i _ q' Hst) as (e' & e1' & Hi & Hs0 & Hsj & ->).
      destruct (tstep_link_shape _ _ _ Hs0) as (y1 & y2 & ->).
      apply (off_link i y1 y2 e' e1'); try done.
    - (* Q-Discard *)
      intros i o q' Hst. exact (fus_discard i o q' Hst).
  Qed.
End mclauses.

(** ** The theorem *)

Section theorem.
  Context (κ : ctable) (cm : option mode).

  Lemma Pm_gfuse_lvl n : mfclosed κ cm (Pm κ cm n) (Pm κ cm n).
  Proof.
    induction n as [n IHn] using oind.
    intros W Ξ T p q h D Ξ' HP Hs Hf Hz HΞ.
    apply (Pm_hcrel κ cm n W (hforget D (gren h Ξ)) Ξ' T q HΞ). clear Ξ' HΞ.
    apply Pm_iff. intros Hn0. revert W Ξ T p HP q h D Hs Hf Hz.
    refine (Pm_ind κ cm n (λ W Ξ T p, ∀ q h D, fside D (mproj (hifc p.1 Ξ)) T (erase p) →
      qfuse h D (mproj (hifc p.1 Ξ)) p q → hfz cm h D Ξ →
      MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W (hforget D (gren h Ξ)) T q) Hn0 _).
    intros W Ξ T [Cp M] B [Cq M'] h D Hs Hf Hz. apply MPbody_intro. intros W1 HW1.
    set (X := λ W Ξ T p, Pm κ cm n W Ξ T p ∧ (∀ q h D, fside D (mproj (hifc p.1 Ξ)) T (erase p) →
      qfuse h D (mproj (hifc p.1 Ξ)) p q → hfz cm h D Ξ →
      MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W (hforget D (gren h Ξ)) T q)).
    assert (mflow κ cm n) as HL by (intros j Hj; by apply IHn).
    assert (mfclosed κ cm X (Pm κ cm n)) as HX.
    { intros W' Ξ0 T0 p0 q0 h0 D0 Ξ0' [_ Hb] Hs0 Hf0 Hz0 HΞ0.
      apply (Pm_hcrel κ cm n W' _ Ξ0' T0 q0 HΞ0). apply Pm_iff. intros _. by apply (Hb q0 h0 D0). }
    assert (∀ W Ξ T p, X W Ξ T p → Pm κ cm n W Ξ T p) as HXP by (by intros ? ? ? ? [? _]).
    pose proof (Pm_body_elim _ _ _ _ _ _ _ _ _ _ _ B HW1) as HC.
    exact (mclauses_q κ cm n Hn0 X (Pm κ cm n) HL HX HXP W1 Ξ T Cp Cq M M' h D Hf Hs Hz HC).
  Qed.


  (** P is closed under fusion: at mode None every fusion, at mode
      [Some N] every renaming of the held ends (design fix F1). *)
  Theorem Pm_gfuse n W Ξ T p q h D :
    Pm κ cm n W Ξ T p → fside D (mproj (hifc p.1 Ξ)) T (erase p) →
    qfuse h D (mproj (hifc p.1 Ξ)) p q → hfz cm h D Ξ → Pm κ cm n W (hforget D (gren h Ξ)) T q.
  Proof. intros HP Hs Hf Hz. eapply (Pm_gfuse_lvl n); [done|done|done|done|apply hcrel_refl]. Qed.
End theorem.

(** At mode None, the theorems of the counter-free relation. *)
Section none_cor.
  Context (κ : ctable).

  Theorem Prel_gfuse n W Σ T p q h D :
    p ∈ P[κ]^W _ n⟦Σ ⊢ T⟧ → fside D Σ T p → gfuse h D Σ p q →
    q ∈ P[κ]^W _ n⟦sdrop D (kren h Σ) ⊢ T⟧.
  Proof.
    intros HP Hs (Hh & Eq & Hm).
    destruct (soup_surj q.2) as [M' HM'].
    destruct (mcrel_lift _ p.2 q.2 M' Hm HM') as (M & HM & Hr).
    assert (p = erase (p.1, M)) as Ep by (unfold erase; simpl; rewrite HM; by destruct p).
    assert (q = erase (q.1, M')) as Eq' by (unfold erase; simpl; rewrite HM'; by destruct q).
    assert (p.1 ## chans_of Σ) as HdΣ by (by destruct Hs).
    assert (mproj (hifc p.1 (hlift Σ)) = Σ) as EΣ by (by apply mproj_hifc_hlift).
    rewrite Ep in HP. apply (Pm_none_lift κ n W Σ T (p.1, M) HdΣ) in HP.
    assert (qfuse h D (mproj (hifc (p.1, M).1 (hlift Σ))) (p.1, M) (q.1, M')) as Hq.
    { simpl. rewrite EΣ. split_and!; [by rewrite <-Ep|done|done]. }
    pose proof (λ Hs' Hq' Hz', Pm_gfuse_lvl κ None n W (hlift Σ) T (p.1, M) (q.1, M') h D (hforget D (gren h (hlift Σ))) HP Hs' Hq' Hz' (hcrel_refl _ _ _)) as H.
    simpl in H. rewrite EΣ in H. specialize (H ltac:(by rewrite <-Ep) ltac:(by simpl in Hq; rewrite EΣ in Hq) I).
    apply Pm_none_rel in H. rewrite <-Eq' in H. simpl in H.
    rewrite hifc_hforget in H by (rewrite Eq; apply union_subseteq_r).
    rewrite (mproj_hifc_fused h D (p.1, M) (hlift Σ) q.1) in H; [|simpl; rewrite EΣ, <-Ep; done|done].
    simpl in H. by rewrite EΣ in H.
  Qed.

  Theorem Prel_fuse n W Σ T p h D :
    fuse_ok h D Σ p → fside D Σ T p → p ∈ P[κ]^W _ n⟦Σ ⊢ T⟧ → pfuse h D p ∈ P[κ]^W _ n⟦sdrop D (kren h Σ) ⊢ T⟧.
  Proof. intros Hh Hs HP. apply (Prel_gfuse n W Σ T p); [done|done|by apply gfuse_pfuse]. Qed.

  (** Renaming the held ends. *)
  Theorem Prel_rename n W Σ T p h :
    pren_ok h Σ p → fside ∅ Σ T p → p ∈ P[κ]^W _ n⟦Σ ⊢ T⟧ → pmap h p ∈ P[κ]^W _ n⟦kren h Σ ⊢ T⟧.
  Proof.
    intros Hh Hs HP. rewrite <-(pfuse_empty h p), <-(sdrop_empty (kren h Σ)).
    apply Prel_fuse; [by apply pren_fuse_ok|done|done].
  Qed.
End none_cor.

(** ** Induction over the steps of cost 0, closed under fusion (P-Connect) *)

(** The pairs of two successive fusions. *)
Lemma hdpairs_compose h h2 D D2 (p q : config) Ξ :
  qfuse h D (mproj (hifc p.1 Ξ)) p q → fuse_ok h2 D2 (mproj (hifc q.1 (hforget D (gren h Ξ)))) (erase q) →
  hdpairs h D Ξ → hdpairs h2 D2 (hforget D (gren h Ξ)) → hdpairs (h2 ∘ h) (D2 ∪ set_map (gch h2) D) Ξ.
Proof.
  intros Hf Hf2 H1 H2 o o' he he' HD Eo F1 F2. simpl in HD, Eo.
  pose proof (fuse_kinj_held h D p Ξ (proj1 Hf)) as Kh.
  assert (gren h Ξ !! h o = Some he) as G1 by (by apply gren_lookup).
  assert (gren h Ξ !! h o' = Some he') as G2 by (by apply gren_lookup).
  assert (D ⊆ q.1) as HDq by (rewrite (proj1 (proj2 Hf)); apply union_subseteq_r).
  pose proof Hf2 as (Hd2 & _ & Hp & HDc2 & _).
  assert (∀ k, ech (h2 k) ∈ D2 → ech k ∉ D) as ND2.
  { intros k Hk HkD. apply (HDc2 (ech (h2 k)) Hk). rewrite (ech_gch h2 k Hd2). apply elem_of_map_2. by apply HDq. }
  apply elem_of_union in HD as [HD|HD].
  { apply (H2 (h o) (h o') he he' HD Eo).
    - rewrite hforget_lookup_ifc; [done|by apply ND2].
    - rewrite hforget_lookup_ifc; [done|]. apply ND2. by rewrite Eo, ech_edual. }
  apply elem_of_map in HD as (d & Ed & Hd).
  assert (∀ k he0, gren h Ξ !! k = Some he0 → pheld (mproj (hifc q.1 (hforget D (gren h Ξ)))) (erase q) k) as HPq.
  { intros k he0 Gk. destruct (decide (ech k ∈ D)) as [HkD|HkD]; [right; simpl; by apply HDq|].
    apply (held_pheld q). apply elem_of_dom. rewrite hforget_lookup_ifc by done. by eexists. }
  pose proof (fuse_chan h2 D2 _ (erase q) (h o) d Hf2 (or_introl (HPq _ _ G1)) (HDq d Hd) Ed) as Ec.
  destruct (Hp (h o) (h o') (HPq _ _ G1) (HPq _ _ G2) Eo) as [E|E].
  - apply (H1 o o' he he'); [by rewrite Ec|done|done|done].
  - exfalso. apply (HDc2 _ E). rewrite Ed. apply elem_of_map_2. by apply HDq.
Qed.

Definition Φfuse (cm : option mode) (Φ : mprel) : mprel :=
  λ W Ξ T p, ∀ h D q Ξ', fside D (mproj (hifc p.1 Ξ)) T (erase p) →
    qfuse h D (mproj (hifc p.1 Ξ)) p q → hfz cm h D Ξ → hcrel cm q.1 (hforget D (gren h Ξ)) Ξ' → Φ W Ξ' T q.

Lemma mrel_compose R1 R2 M M' M'' : mrel R1 M M' → mrel R2 M' M'' → mrel (λ a c, ∃ b, R1 a b ∧ R2 b c) M M''.
Proof.
  intros H1 H2 i. specialize (H1 i). specialize (H2 i).
  destruct (M !! i), (M' !! i), (M'' !! i); try done. by eapply crel_compose.
Qed.

(** Two fusions in a row are one fusion. *)
Lemma qfuse_compose h g D D' Σ (p q r : config) :
  qfuse h D Σ p q → qfuse g D' (sdrop D (kren h Σ)) q r →
  qfuse (g ∘ h) (D' ∪ set_map (gch g) D) Σ p r ∧
  sdrop D' (kren g (sdrop D (kren h Σ))) = sdrop (D' ∪ set_map (gch g) D) (kren (g ∘ h) Σ).
Proof.
  intros Hq Hr. destruct (gfuse_compose h g D D' Σ (erase p) (erase q) (erase r) (qfuse_gfuse _ _ _ _ _ Hq) (qfuse_gfuse _ _ _ _ _ Hr))
    as [(Ho & Ec & _) Eenv].
  pose proof Hq as (Hh & Eq & Mq). pose proof Hr as (Hg & Er & Mr).
  split; [split_and!|done].
  - done.
  - done.
  - eapply mrel_mono; [|exact (mrel_compose _ _ _ _ _ Mq Mr)].
    intros e e'. apply crel_mono. intros o o'' _ (o' & H1 & H2) Ho'. simpl.
    rewrite (H1 Ho') in H2. apply H2.
    assert (pheld Σ (erase p) o ∨ pheld Σ (erase p) (edual o)) as [Hp'|Hp'].
    { unfold pheld. simpl. rewrite ech_edual. tauto. }
    + pose proof (pheld_q h D Σ (erase p) (erase q) o (qfuse_gfuse _ _ _ _ _ Hq) Hp') as [A|A]; simpl in A; tauto.
    + pose proof (pheld_q h D Σ (erase p) (erase q) _ (qfuse_gfuse _ _ _ _ _ Hq) Hp') as A. rewrite (proj1 Hh) in A.
      unfold pheld in A. simpl in A. rewrite ech_edual in A. tauto.
Qed.

Section fuse_ind.
  Context (κ : ctable) (cm : option mode).

  Lemma Φfuse_closed n (Φ : mprel) :
    mfclosed κ cm (λ W Ξ T p, Pm κ cm n W Ξ T p ∧ Φfuse cm Φ W Ξ T p)
      (λ W Ξ T p, Pm κ cm n W Ξ T p ∧ Φfuse cm Φ W Ξ T p).
  Proof.
    intros W Ξ T p q h D Ξ1 [HP HΦ] Hs Hf Hz HΞ1. split; [by eapply Pm_gfuse_lvl|].
    intros h2 D2 r Ξ'' Hs2 Hf2 Hz2 HΞ''.
    set (Σ := mproj (hifc p.1 Ξ)).
    assert (kinj h Σ) as Hk by (apply (fuse_ok_kinj h D _ _ (proj1 Hf))).
    assert (D ⊆ q.1) as HDq by (rewrite (proj1 (proj2 Hf)); apply union_subseteq_r).
    assert (mproj (hifc q.1 (hforget D (gren h Ξ))) = sdrop D (kren h Σ)) as EΣq.
    { rewrite hifc_hforget by done. apply (mproj_hifc_fused h D p Ξ q.1); [apply Hf|apply Hf]. }
    assert (senv_eqv (sdrop D (kren h Σ)) (mproj (hifc q.1 Ξ1))) as HE1.
    { rewrite <-EΣq. destruct cm; simpl in HΞ1; [rewrite HΞ1; apply senv_eqv_refl|exact HΞ1]. }
    assert (dcomm h2) as Hd2 by (by destruct Hf2 as ((? & _) & _)).
    assert (qfuse h2 D2 (sdrop D (kren h Σ)) q r) as Hf2' by (by eapply qfuse_conv).
    destruct (qfuse_compose h h2 D D2 Σ p q r Hf Hf2') as [Hf' Eenv].
    apply (HΦ (h2 ∘ h) (D2 ∪ set_map (gch h2) D) r Ξ''); [exact Hs|exact Hf'| |].
    - unfold hfz in *. destruct cm as [N|]; simpl in *; [|done]. subst Ξ1.
      apply (hdpairs_compose h h2 D D2 p q Ξ Hf); [exact (proj1 Hf2)|exact Hz|exact Hz2].
    - destruct cm as [N|]; simpl in HΞ1, HΞ'' |- *.
      + subst Ξ1. rewrite <-HΞ''.
        pose proof (fuse_kinj_held h D p Ξ (proj1 Hf)) as Kh.
        assert (∀ k, k ∈ dom (gren h Ξ) → pheld (mproj (hifc q.1 (hforget D (gren h Ξ)))) (erase q) k) as HPq.
        { intros k [he0 Gk]%elem_of_dom. destruct (decide (ech k ∈ D)) as [HkD|HkD]; [right; simpl; by apply HDq|].
          apply (held_pheld q). apply elem_of_dom. rewrite hforget_lookup_ifc by done. by eexists. }
        pose proof (proj1 Hf2) as Hfo2. pose proof Hfo2 as (_ & Hi2 & _).
        assert (kinj h2 (gren h Ξ)) as K0 by (apply (kinj_of_inj h2 (pheld (mproj (hifc q.1 (hforget D (gren h Ξ)))) (erase q))); [exact Hi2|exact HPq]).
        rewrite <-(gren_hforget h2 (set_map (gch h2) D) D (gren h Ξ) K0).
        * rewrite hforget_hforget, gren_gren; [done|done|done].
        * intros o Ho. split.
          -- intros (d & Ed & Hd0)%elem_of_map. by rewrite (fuse_chan h2 D2 _ (erase q) o d Hfo2 (or_introl (HPq o Ho)) (HDq d Hd0) Ed).
          -- intros A. rewrite (ech_gch h2 o Hd2). by apply elem_of_map_2.
      + eapply senv_eqv_trans; [|exact HΞ''].
        rewrite (hifc_hforget r.1 (D2 ∪ set_map (gch h2) D)) by (rewrite (proj1 (proj2 Hf')); apply union_subseteq_r).
        rewrite (hifc_hforget r.1 D2) by (rewrite (proj1 (proj2 Hf2)); apply union_subseteq_r).
        rewrite (mproj_hifc_fused (h2 ∘ h) (D2 ∪ set_map (gch h2) D) p Ξ r.1); [|apply Hf'|apply Hf'].
        rewrite (mproj_hifc_fused h2 D2 q Ξ1 r.1); [|apply Hf2|apply Hf2].
        fold Σ. rewrite <-Eenv. apply senv_eqv_sdrop, senv_eqv_kren; [|exact HE1].
        apply (fuse_ok_kinj h2 D2 _ _ (proj1 Hf2')).
  Qed.

  Lemma MPbody_gfuse n (X : mprel) W Ξ T p q h D : olt ozero n → mfclosed κ cm X X →
    (∀ W Ξ T p, X W Ξ T p → Pm κ cm n W Ξ T p) → fside D (mproj (hifc p.1 Ξ)) T (erase p) →
    qfuse h D (mproj (hifc p.1 Ξ)) p q → hfz cm h D Ξ →
    MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X W Ξ T p →
    MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X W (hforget D (gren h Ξ)) T q.
  Proof.
    destruct p as [Cp M], q as [Cq M']. intros Hn HX HXP Hs Hf Hz B. apply MPbody_intro. intros W1 HW1.
    assert (mflow κ cm n) as HL by (intros j Hj; apply Pm_gfuse_lvl).
    exact (mclauses_q κ cm n Hn X X HL HX HXP W1 Ξ T Cp Cq M M' h D Hf Hs Hz (Pm_body_elim _ _ _ _ _ _ _ _ _ _ _ B HW1)).
  Qed.

  Lemma Pm_ind_fuse n (Φ : mprel) : olt ozero n →
    (∀ W Ξ Ξ' T q, hcrel cm q.1 Ξ Ξ' → Φ W Ξ T q → Φ W Ξ' T q) →
    (∀ W Ξ T p, MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n)
        (λ W Ξ T p, Pm κ cm n W Ξ T p ∧ Φfuse cm Φ W Ξ T p) W Ξ T p → Φ W Ξ T p) →
    ∀ W Ξ T p, Pm κ cm n W Ξ T p → Φfuse cm Φ W Ξ T p.
  Proof.
    intros Hn HΦc Hind. refine (Pm_ind κ cm n _ Hn _). intros W Ξ T p B h D q Ξ' Hs Hf Hz HΞ'.
    apply (HΦc _ _ Ξ' _ _ HΞ'). apply Hind.
    apply (MPbody_gfuse n _ W Ξ T p q h D Hn (Φfuse_closed n Φ)); [by intros ? ? ? ? [? _]|done|done|done|done].
  Qed.

  Lemma Φfuse_id (Φ : mprel) W Ξ T p : fside ∅ (mproj (hifc p.1 Ξ)) T (erase p) →
    Φfuse cm Φ W Ξ T p → Φ W Ξ T p.
  Proof.
    intros Hs H. assert (qfuse id ∅ (mproj (hifc p.1 Ξ)) p p) as Hq.
    { split_and!; [apply fuse_ok_id| |].
      - simpl. symmetry. rewrite (right_id_L ∅ (∪)). apply set_eq. intros c. rewrite elem_of_map. unfold gch. simpl.
        split; [by intros (? & -> & ?)|eauto].
      - intros i. destruct (p.2 !! i); [apply crel_refl; by intros|done]. }
    apply (H id ∅ p Ξ Hs Hq (hfz_id cm Ξ)). rewrite gren_id, hforget_empty; [apply hcrel_refl|done].
  Qed.
End fuse_ind.
