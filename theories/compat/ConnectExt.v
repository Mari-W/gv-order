(** * P-Connect, offers of the composite on interface ends (on held ends)

    An offer of the composite is an offer of the side of its thread on an
    interface end. The side's clause gives its successor and its held
    ends; the composite's held ends are those with the other side's
    unchanged ([hnext_frame]). The lemmas are stated for an acting side
    A and a passive side B ([offers]); compat/ConnectExtMsg.v
    instantiates them with A = q1 and with A = q2. Close, select, branch
    and link change the interface of side A only. *)

From GV Require Export compat.ConnectLink compat.ConnectSendEnv.
From GV Require Import compat.Blind.

Lemma qconn_comm (q1 q2 : config) K : q1.2 ##ₘ q2.2 → qconn q1 q2 K = qconn q2 q1 K.
Proof. intros H. unfold qconn. f_equal; [clear; set_solver|by apply map_union_comm]. Qed.

Lemma conn_del_iface1 Σ1 ΣC C1 Σ2 ΣD C2 o :
  conn Σ1 ΣC C1 Σ2 ΣD C2 → conn (delete o Σ1) ΣC C1 Σ2 ΣD C2.
Proof.
  intros [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
  assert (chans_of (delete o Σ1) ⊆ chans_of Σ1) as Hs by (apply chans_of_mono; rewrite dom_delete_L; set_solver).
  constructor; try done.
  - by apply map_disjoint_delete_l.
  - apply (pfree_sub _ Σ1); [rewrite dom_delete_L; set_solver|done].
  - clear -Hs H12. set_solver.
  - clear -Hs H1C. set_solver.
  - clear -Hs HC1. set_solver.
  - clear -Hs HC2. set_solver.
Qed.

(** The steps of an offer. *)
Lemma off_inv (q : config) i σ q' : istep q (EvOffer i σ) q' →
  ∃ e e', q.2 !! i = Some e ∧ tstep e (LSess σ) e' ∧ subjs σ ## q.1 ∧ q' = (q.1 ∖ sentc σ, <[i := e']> q.2).
Proof. intros H. inversion H; subst. simpl. eauto 10. Qed.

(** An offer on ends outside K keeps the entries of K. *)
Lemma off_shD C i σ (Ξ Ξ' : held) (K : gset chan) : hnext C (EvOffer i σ) Ξ Ξ' →
  (∀ o, o ∈ sends σ → ech o ∉ K) → (∀ o, ech o ∈ K → ech o ∉ C) → hshD id K Ξ Ξ'.
Proof.
  intros (Ξ0 & Hnx & Hg) HK HKC. simpl in Hg. apply hghost_empty in Hg as ->.
  destruct σ as [o w|o w|o|o b|o b|os]; simpl in Hnx, HK.
  - destruct Hnx as (Mw & S0 & x & a & m & ξ & U & S & Ξ1 & Ξ2 & _ & _ & _ & Hl & Hq & ->).
    apply hshD_insert; [simpl; apply HK; clear; set_solver|]. apply hshD_filter.
    eapply hshD_trans; [by eapply hshD_hlow|]. apply (hshD_hopen _ _ C Mw); [|exact Hq].
    intros k Hk. unfold id in Hk. by apply HKC.
  - done.
  - destruct Hnx as (Ξ1 & _ & Hl & ->). apply hshD_delete. by eapply hshD_hlow.
  - destruct Hnx as (S0 & x & a & m & S1 & S2 & Ξ1 & _ & _ & Hl & ->).
    apply hshD_insert; [simpl; apply HK; clear; set_solver|]. by eapply hshD_hlow.
  - destruct Hnx as (S0 & x & a & m & S1 & S2 & Ξ1 & _ & _ & Hl & ->).
    apply hshD_insert; [simpl; apply HK; clear; set_solver|]. by eapply hshD_hlow.
  - destruct Hnx as (o1 & o2 & _ & _ & _ & ->). apply hshD_delete, hshD_delete, hshD_refl.
Qed.

(** An offer of a side commutes with forgetting the cut channels K: a
    close, a choice and a link act on ends off K. *)
Lemma hstep_forget_off C K i σ (X X' : held) : K ## C → (∀ o, o ∈ sends σ → ech o ∉ K) →
  (∀ o w, σ ≠ SSend o w) → hstep C (EvOffer i σ) X X' → hstep (C ∪ K) (EvOffer i σ) (hforget K X) (hforget K X').
Proof.
  intros HK Hoff Hno Hs.
  assert (∀ o he, ech o ∉ K → X !! o = Some he → hforget K X !! o = Some he) as Hl.
  { intros o he Ho E. by rewrite hforget_lookup_ifc. }
  destruct σ as [o w|o w|o|o b|o b|os]; simpl in Hs, Hoff |- *; [by destruct (Hno o w)|done| | | |].
  - destruct Hs as (X1 & [en Ho] & La & ->). exists (hforget K X1).
    split_and!; [exists en; apply Hl; [apply Hoff; set_solver|done]|by apply hlow_hforget|].
    by rewrite hforget_delete.
  - destruct Hs as (S0 & x & a & m & S1 & S2 & X1 & E & U & La & ->).
    exists S0, x, a, m, S1, S2, (hforget K X1). split_and!; [apply Hl; [apply Hoff; set_solver|done]|done|by apply hlow_hforget|].
    rewrite hforget_insert; [done|apply Hoff; set_solver].
  - destruct Hs as (S0 & x & a & m & S1 & S2 & X1 & E & U & La & ->).
    exists S0, x, a, m, S1, S2, (hforget K X1). split_and!; [apply Hl; [apply Hoff; set_solver|done]|done|by apply hlow_hforget|].
    rewrite hforget_insert; [done|apply Hoff; set_solver].
  - destruct Hs as (o1 & o2 & -> & Ne & (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & Hl1 & Hl2 & Hl3) & ->).
    exists o1, o2. split_and!; [done|done| |by rewrite !hforget_delete].
    exists S1, S2, x, a1, m1, a2, m2.
    split_and!; [apply Hl; [apply Hoff; set_solver|done]|apply Hl; [apply Hoff; set_solver|done]|done..].
Qed.

(** An offered send of a side over the forgotten cut channels K. A sent
    cut end leaves K: the staying dual end on the other side takes its own
    protocol again, or enters again idle when the cut pair was idle. *)
Lemma hsnd_forget C K i o Mw (X X' : held) : K ## C → ech o ∉ K →
  (∀ e he, X !! e = Some he → ech e ∈ K → ech e ∈ mchans Mw → e ∉ Mw →
     fle he.2.2.1 he.2.2.2.1 ∧ is_Some he.2.2.2.1) →
  hsnd C Mw i o X X' →
  hsnd (C ∪ K) Mw i o (hforget K X) (hforget (K ∖ mchans Mw) X').
Proof.
  intros HK Ho Hst Hs.
  destruct Hs as (S0 & x & a & m & ξ & U & S & X1 & X2 & E & Uf & Hw & Hl & [Ho1 Ho2] & ->).
  set (K' := K ∖ mchans Mw).
  set (Y2 := filter (λ oe : cend * hentry, oe.1 ∉ Mw) (hforget K' X2) ∪
             filter (λ oe : cend * hentry, oe.1 ∈ Mw) (hforget K X2)).
  assert (∀ k, Y2 !! k = if decide (k ∈ Mw) then hforget K X2 !! k else hforget K' X2 !! k) as LY.
  { intros k. unfold Y2. rewrite lookup_union, !map_lookup_filter.
    destruct (hforget K' X2 !! k) eqn:A, (hforget K X2 !! k) eqn:B; simpl;
      repeat case_guard; simpl; try done; case_decide; done. }
  assert (∀ k he0, X1 !! k = Some he0 → ech k ∉ C → X2 !! k = Some he0) as X12.
  { intros k he0 E0 Hk. destruct (Ho1 k he0 E0) as (S' & E' & [(A & _)|HS]); [done|subst S'].
    rewrite E'. by destruct he0 as [? [[? ?] ?]]. }
  assert (∀ k, X1 !! k = None → ech k ∉ C → X2 !! k = None) as X12n.
  { intros k E0 Hk. destruct (X2 !! k) as [he2|] eqn:E2; [|done]. by destruct (Ho2 k he2 E2 E0) as (A & _). }
  exists S0, x, a, m, ξ, U, S, (hforget K X1), Y2. split_and!.
  - by rewrite hforget_lookup_ifc.
  - done.
  - intros e He. destruct (Hw e He) as [A|[A B]].
    + destruct (decide (e ∈ dom (hforget K X))) as [D|D]; [left; by apply holds_hforget_r|right].
      split; [done|]. destruct A as [en E']. apply not_elem_of_dom in D.
      apply hforget_lookup_None in D as [D|(he & E'' & HKe & _)]; [by rewrite E' in D|set_solver].
    + right. split; [intros Z; apply A, (dom_hforget K X), Z|set_solver].
  - by apply hlow_hforget.
  - split.
    + intros k he E1. apply hforget_lookup_Some in E1 as (he0 & E0 & [[Hk ->]|(Hk & Hi & ->)]).
      * destruct (Ho1 k he0 E0) as (S' & E' & HS). exists S'. rewrite LY.
        assert (ech k ∉ K') as Hk' by (unfold K'; set_solver).
        split; [case_decide; rewrite hforget_lookup_ifc by done; done|].
        destruct HS as [(A & B & Cc)|HS]; [left; split_and!; [set_solver|done|done]|by right].
      * assert (ech k ∉ C) as Hc by set_solver. pose proof (X12 k he0 E0 Hc) as E2. rewrite LY.
        case_decide as Hf.
        -- exists sres. split; [|by right]. rewrite hforget_lookup_Some. exists he0. split; [done|]. right. by split_and!.
        -- destruct (decide (ech k ∈ mchans Mw)) as [Hc'|Hc'].
           ++ exists he0.2.1.1. rewrite hforget_lookup_ifc by (unfold K'; set_solver). rewrite E2.
              split; [by destruct he0 as [? [[? ?] ?]]|left; split_and!; [set_solver|by apply mchans_out|done]].
           ++ exists sres. split; [|by right]. rewrite hforget_lookup_Some. exists he0. split; [done|]. right.
              split_and!; [unfold K'; set_solver|done|done].
    + intros k he' E1 N1. rewrite LY in E1. apply hforget_lookup_None in N1 as [N1|(he0 & E0 & Hk & Hi)].
      * destruct (decide (ech k ∈ K)) as [Hk|Hk].
        { exfalso. assert (ech k ∉ C) as Hc by set_solver. pose proof (X12n k N1 Hc) as N2.
          case_decide; rewrite lookup_hforget, N2 in E1; done. }
        assert (hforget K X2 !! k = X2 !! k ∧ hforget K' X2 !! k = X2 !! k) as [F1 F2]
          by (split; apply hforget_lookup_ifc; unfold K'; set_solver).
        assert (X2 !! k = Some he') as E2 by (case_decide; congruence).
        destruct (Ho2 k he' E2 N1) as (A & B & Cc). split_and!; [set_solver|done..].
      * assert (ech k ∉ C) as Hc by set_solver. pose proof (X12 k he0 E0 Hc) as E2.
        case_decide as Hf.
        { exfalso. rewrite lookup_hforget, E2 in E1. simpl in E1. by rewrite !decide_True in E1. }
        destruct (decide (ech k ∈ mchans Mw)) as [Hc'|Hc'].
        2:{ exfalso. rewrite lookup_hforget, E2 in E1. simpl in E1. rewrite !decide_True in E1; [done|done|unfold K'; set_solver]. }
        rewrite hforget_lookup_ifc, E2 in E1 by (unfold K'; set_solver). injection E1 as <-.
        assert (k ∈ dom X) as [heX EX]%elem_of_dom by (rewrite <-(hlow_dom _ _ _ _ Hl); by eapply elem_of_dom_2).
        destruct (Hst k heX EX Hk Hc' Hf) as (Hc1 & Hc2).
        pose proof (hlow_idle_back _ _ _ _ _ _ Hl E0 Hi) as E0'. rewrite EX in E0'. injection E0' as ->.
        split_and!; [set_solver|by apply mchans_out|done].
  - unfold K'. rewrite hforget_insert by set_solver. f_equal. rewrite hforget_filter_key by (intros; simpl; tauto).
    apply map_eq. intros k. rewrite !map_lookup_filter, LY. simpl.
    destruct (decide (k ∈ Mw)) as [Hf|Hf].
    + destruct (hforget K X2 !! k), (hforget (K ∖ mchans Mw) X2 !! k); simpl; repeat case_guard; simpl; try done; tauto.
    + done.
Qed.

(** The same two lemmas from a configuration without restricted channels:
    the update of an offer on the forgotten held ends. *)
Lemma hnext_off_forget C i σ (X X' : held) : (∀ o, o ∈ sends σ → ech o ∉ C) → (∀ o w, σ ≠ SSend o w) →
  hstep ∅ (EvOffer i σ) X X' → hnext C (EvOffer i σ) (hforget C X) (hforget C X').
Proof.
  intros Hoff Hno Hs. exists (hforget C X'). split; [|simpl; apply hghost_refl].
  pose proof (hstep_forget_off ∅ C i σ X X' ltac:(set_solver) Hoff Hno Hs) as H.
  by rewrite (left_id_L ∅ (∪)) in H.
Qed.

Lemma hsnd_send_forget C i o Mw (X X' : held) : ech o ∉ C →
  (∀ e he, X !! e = Some he → ech e ∈ C → ech e ∈ mchans Mw → e ∉ Mw →
     fle he.2.2.1 he.2.2.2.1 ∧ is_Some he.2.2.2.1) →
  hsnd ∅ Mw i o X X' →
  hsnd C Mw i o (hforget C X) (hforget (C ∖ mchans Mw) X').
Proof.
  intros Ho Hc Hs.
  pose proof (hsnd_forget ∅ C i o Mw X X' ltac:(set_solver) Ho Hc Hs) as H.
  by rewrite (left_id_L ∅ (∪)) in H.
Qed.

(** The payload environment of a side's offered send over the composite. *)
Lemma hsend_out_forget Cs C K i (Ξ : held) Ψ : Cs ⊆ C → K ⊆ C →
  hsend_out Cs i Ξ Ψ → hsend_out C i (hforget K Ξ) Ψ.
Proof.
  intros HC HKC H. intros e en E He.
  apply hforget_lookup_Some in E as (he0 & E0 & [[Hk Eh]|(Hk & Hi & Eh)]).
  - subst he0. destruct (H e en E0 He) as (S & a' & E' & H1 & H3). exists S, a'. split_and!; [done| |done].
    intros Hc. apply H1. set_solver.
  - destruct he0 as [t en0]. simpl in Eh, Hi. injection Eh as Ei Ee. subst. simpl.
    destruct (H e en0 E0 He) as (S & a' & E' & H1 & H3). exists S, a'. split_and!; [done| |].
    + intros Hc. exfalso. set_solver.
    + simpl. destruct H3 as [[A _]|A]; [done|by right].
Qed.

(** Forgetting K commutes with adding entries off K. *)
Lemma hforget_union_off K (A B : held) : (∀ k, k ∈ dom B → ech k ∉ K) → dom A ## dom B →
  hforget K (A ∪ B) = hforget K A ∪ B.
Proof.
  intros HB Hd. apply map_eq. intros k. rewrite lookup_union, !lookup_hforget, lookup_union.
  destruct (A !! k) as [a|] eqn:EA, (B !! k) as [b|] eqn:EB; simpl.
  - exfalso. apply (Hd k); by eapply elem_of_dom_2.
  - by repeat case_decide.
  - rewrite decide_False; [done|apply HB; by eapply elem_of_dom_2].
  - done.
Qed.

(** Helpers of the send and receive cases. *)
Local Notation fin := GV.compat.ConnectSplit.fin.
Definition mfin (Σ : senv) (Ψ : menv) : menv := filter (λ kv : cend * mentry, kv.1 ∈ dom Σ) Ψ.

Lemma mproj_mfin Σ Ψ : mproj (mfin Σ Ψ) = fin Σ (mproj Ψ).
Proof.
  apply map_eq. intros k. apply option_eq. intros v. unfold mproj, mfin.
  rewrite fin_lookup, !lookup_fmap, !fmap_Some. setoid_rewrite map_lookup_filter_Some. simpl.
  split; [intros (en & [E D] & ->); split; [by exists en|done]|intros [(en & E & ->) D]; by exists en].
Qed.

Lemma sub_K (C1 C2 K M K' : gset chan) : (C1 ∪ C2 ∪ K) ∖ M = (C1 ∖ M) ∪ C2 ∪ K' → (C1 ∖ M) ## K' → C2 ## K' → K' ⊆ K.
Proof. set_solver. Qed.

Lemma hsub3 (ΞA ΞB : held) (X Y Z : menv) : dom ΞA ## dom ΞB → X ⊆ hview ΞA → Y ⊆ hview ΞA → Z ⊆ hview ΞB →
  X ∪ (Y ∪ Z) ⊆ hview (ΞA ∪ ΞB).
Proof.
  intros Hd HX HY HZ. unfold hview. rewrite map_fmap_union.
  assert (snd <$> ΞA ##ₘ snd <$> ΞB) as Hd' by (apply map_disjoint_dom; rewrite !dom_fmap_L; done).
  apply map_union_least; [etransitivity; [exact HX|by apply map_union_subseteq_l]|].
  apply map_union_least; [etransitivity; [exact HY|by apply map_union_subseteq_l]|].
  etransitivity; [exact HZ|by apply map_union_subseteq_r].
Qed.

Lemma chans_of_insert_dom (Σ : senv) o v : o ∈ dom Σ → chans_of (<[o := v]> Σ) = chans_of Σ.
Proof. intros Ho. unfold chans_of. rewrite dom_insert_L. f_equal. clear -Ho. set_solver. Qed.

(** A decrement of a union whose second part has other holders. *)
Lemma hlow_split i X (Ξa Ξb Ξq : held) : hlow i X (Ξa ∪ Ξb) Ξq → (∀ o he, Ξb !! o = Some he → he.1 ≠ i) →
  dom Ξa ## dom Ξb → ∃ Ξqa, hlow i X Ξa Ξqa ∧ Ξq = Ξqa ∪ Ξb.
Proof.
  intros (Hd & Hk & Hdec) Hb Hdj.
  assert (∀ o he, Ξb !! o = Some he → Ξq !! o = Some he) as Kb.
  { intros o he E. apply Hk; [|left; by apply (Hb o)]. rewrite lookup_union_r; [done|].
    apply not_elem_of_dom. intros A. apply (Hdj o A). by eapply elem_of_dom_2. }
  exists (filter (λ kv : cend * hentry, kv.1 ∈ dom Ξa) Ξq). split; [unfold hlow; split_and!|].
  - apply set_eq. intros k. rewrite elem_of_dom. split.
    + intros [v Hv]. apply map_lookup_filter_Some in Hv as [_ Hv]. done.
    + intros Hka. assert (k ∈ dom Ξq) as Hkq by (rewrite Hd, dom_union_L; clear -Hka; set_solver).
      apply elem_of_dom in Hkq as [v Hv]. exists v. by apply map_lookup_filter_Some.
  - intros o he E Hc. apply map_lookup_filter_Some. split; [|by eapply elem_of_dom_2].
    apply Hk; [by apply lookup_union_Some_l|done].
  - intros o en E HoX HoM. destruct (Hdec o en (lookup_union_Some_l _ _ _ _ E) HoX HoM) as [A B]. split.
    + intros Hid. apply map_lookup_filter_Some. split; [by apply A|by eapply elem_of_dom_2].
    + intros Hid. destruct (B Hid) as (a' & E' & Ha). exists a'. split; [|done].
      apply map_lookup_filter_Some. split; [done|by eapply elem_of_dom_2].
  - apply map_eq. intros k. rewrite lookup_union. destruct (decide (k ∈ dom Ξa)) as [Ka|Ka].
    + destruct (Ξq !! k) as [v|] eqn:Eq.
      * rewrite (map_lookup_filter_Some_2 _ _ _ _ Eq) by done. by destruct (Ξb !! k).
      * exfalso. apply not_elem_of_dom in Eq. rewrite Hd, dom_union_L in Eq. clear -Eq Ka. set_solver.
    + assert (filter (λ kv : cend * hentry, kv.1 ∈ dom Ξa) Ξq !! k = None) as ->.
      { apply map_lookup_filter_None. right. intros ? _. done. }
      destruct (Ξb !! k) as [he|] eqn:Eb; simpl; [by rewrite (Kb k he Eb)|].
      apply not_elem_of_dom. rewrite Hd, dom_union_L. apply not_elem_of_union. split; [done|by apply not_elem_of_dom].
Qed.

(** The steps of a discard. *)
Lemma dis_inv (q : config) i o π q' : istep q (EvSolo i (LDiscard o) π) q' →
  ∃ e e', q.2 !! i = Some e ∧ tstep e (LDiscard o) e' ∧ q' = (q.1 ∖ {[ech o]}, <[i := e']> q.2).
Proof.
  intros H. inversion H as [C0 M0 i0 α e e' Hi Hst Hα| | | | | | | |C0 M0 i0 e o0 e' Hi Hst]; subst.
  - destruct Hα as [Hα|Hα]; discriminate.
  - simpl. eauto 10.
Qed.

(** A discard of a restricted end of side 1: the other end joins the
    interface of side 1. *)
Lemma conn_release_loc Σ1 ΣC C1 Σ2 ΣD C2 o (Σo : senv) :
  conn Σ1 ΣC C1 Σ2 ΣD C2 → ech o ∈ C1 → dom Σo ⊆ {[edual o]} →
  conn (Σo ∪ Σ1) ΣC (C1 ∖ {[ech o]}) Σ2 ΣD C2.
Proof.
  intros [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2] Ho Hdo.
  assert (chans_of Σo ⊆ {[ech o]}) as Co.
  { intros c (k & Hk & <-)%elem_of_chans_of_iff. apply Hdo, elem_of_singleton in Hk as ->.
    rewrite ech_edual. set_solver. }
  assert (chans_of (Σo ∪ Σ1) ⊆ {[ech o]} ∪ chans_of Σ1) as C1s by (rewrite chans_of_union; set_solver).
  assert (∀ k, k ∈ dom Σ1 → ech k ≠ ech o) as N1.
  { intros k Hk E. apply (HC1 (ech o) Ho). rewrite <-E. apply elem_of_union_l, elem_of_union_l. by apply elem_of_chans_of. }
  assert (∀ k, k ∈ dom ΣC → ech k ≠ ech o) as NC.
  { intros k Hk E. apply (HC1 (ech o) Ho). rewrite <-E. apply elem_of_union_r. by apply elem_of_chans_of. }
  assert (∀ k, k ∈ dom Σo → ech k = ech o) as Eo.
  { intros k Hk. apply Hdo, elem_of_singleton in Hk as ->. apply ech_edual. }
  constructor.
  - apply map_disjoint_union_l. split; [|done]. apply map_disjoint_dom. intros k A B.
    apply (NC k B). by apply Eo.
  - done.
  - done.
  - intros k Hk Hk'. rewrite dom_union_L in Hk, Hk'. apply elem_of_union in Hk as [Hk|Hk], Hk' as [Hk'|Hk'].
    + apply Hdo, elem_of_singleton in Hk, Hk'. rewrite Hk in Hk'. by apply (edual_ne (edual o)).
    + apply (N1 _ Hk'). rewrite ech_edual. by apply Eo.
    + apply (N1 _ Hk). rewrite <-(ech_edual k). by apply Eo.
    + by apply (Hf1 k).
  - done.
  - done.
  - assert (ech o ∉ chans_of Σ2) as Hx by (clear -Ho HC1; set_solver). intros c A B. apply C1s, elem_of_union in A as [A|A]; [apply elem_of_singleton in A as ->; by apply Hx|by apply (H12 c)].
  - assert (ech o ∉ chans_of ΣC) as Hx by (clear -Ho HC1; set_solver). intros c A B. apply C1s, elem_of_union in A as [A|A]; [apply elem_of_singleton in A as ->; by apply Hx|by apply (H1C c)].
  - done.
  - clear -HCC. set_solver.
  - intros c A B. apply elem_of_difference in A as [A Nc]. apply (HC1 c A).
    apply elem_of_union in B as [B|B]; [apply elem_of_union in B as [B|B]|]; [|by apply elem_of_union_l, elem_of_union_r|by apply elem_of_union_r].
    apply C1s, elem_of_union in B as [B|B]; [exfalso; by apply Nc|by apply elem_of_union_l, elem_of_union_l].
  - assert (ech o ∉ C2) as Hx by (clear -Ho HCC; set_solver). intros c A B. apply (HC2 c A).
    apply elem_of_union in B as [B|B]; [apply elem_of_union in B as [B|B]|]; [|by apply elem_of_union_l, elem_of_union_r|by apply elem_of_union_r].
    apply C1s, elem_of_union in B as [B|B]; [apply elem_of_singleton in B as ->; exfalso; by apply Hx|by apply elem_of_union_l, elem_of_union_l].
Qed.

(** A discard of a cut end of side 1 releases the channel: the cut loses
    it and the other end joins the interface of side 2. *)
Lemma conn_release_cut Σ1 ΣC C1 Σ2 ΣD C2 o v :
  conn Σ1 ΣC C1 Σ2 ΣD C2 → o ∈ dom ΣC →
  conn Σ1 (delete o ΣC) C1 (<[edual o := v]> Σ2) (delete (edual o) ΣD) C2.
Proof.
  intros Hc Ho.
  pose proof (cls_C _ _ _ _ _ _ Hc o Ho) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
  assert (ech o ∈ chans_of ΣC) as Ec by (by apply elem_of_chans_of).
  destruct (conn_del _ _ _ _ _ _ o Hc Ho) as [Hc' HK].
  pose proof Hc as [_ _ _ _ _ _ _ H1C0 H2C0 _ HC10 HC20].
  destruct Hc' as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
  assert (chans_of (<[edual o := v]> Σ2) = {[ech o]} ∪ chans_of Σ2) as E2.
  { unfold chans_of. rewrite dom_insert_L, set_map_union_L, set_map_singleton_L, ech_edual. done. }
  assert (ech o ∉ chans_of (delete o ΣC)) as Nc by (rewrite HK; set_solver).
  constructor.
  - done.
  - apply map_disjoint_insert_l. split; [|done]. rewrite lookup_delete_eq. done.
  - done.
  - done.
  - intros k Hk Hk'. rewrite dom_insert_L in Hk, Hk'. apply elem_of_union in Hk as [Hk|Hk], Hk' as [Hk'|Hk'].
    + apply elem_of_singleton in Hk, Hk'. rewrite Hk in Hk'. by apply (edual_ne (edual o)).
    + apply elem_of_singleton in Hk. subst k. rewrite edual_edual in Hk'. by apply N2.
    + apply elem_of_singleton, edual_inj in Hk' as ->. by apply N2.
    + by apply (Hf2 k).
  - done.
  - rewrite E2. assert (ech o ∉ chans_of Σ1) as Hx by (clear -Ec H1C0; set_solver). clear -H12 Hx. set_solver.
  - done.
  - rewrite E2. clear -H2C Nc. set_solver.
  - done.
  - rewrite E2. assert (ech o ∉ C1) as Hx by (clear -Ec HC10; set_solver). clear -HC1 Hx. set_solver.
  - rewrite E2. assert (ech o ∉ C2) as Hx by (clear -Ec HC20; set_solver). clear -HC2 Hx. set_solver.
Qed.

(** The held ends of the composite after a discard of a cut end of
    side 1: the dual end held by side 2 leaves the cut. *)
Lemma hforget_release K (A B : held) o :
  ech o ∈ K → o ∉ dom B → edual o ∉ dom A →
  hforget (K ∖ {[ech o]}) (delete o A ∪ B) =
    filter (λ kv : cend * hentry, kv.1 = edual o) B ∪ delete o (delete (edual o) (hforget K (A ∪ B))).
Proof.
  intros HK HB HA. apply map_eq. intros k.
  assert (o ≠ edual o) as Ne by (apply not_eq_sym, edual_ne).
  destruct (decide (k = o)) as [->|Nk1]; [|destruct (decide (k = edual o)) as [->|Nk2]].
  - rewrite (lookup_union_r (filter (λ kv : cend * hentry, kv.1 = edual o) B)); [|apply map_lookup_filter_None; left; by apply not_elem_of_dom].
    rewrite lookup_delete_eq. apply hforget_lookup_None. left. apply lookup_union_None.
    split; [apply lookup_delete_eq|by apply not_elem_of_dom].
  - rewrite hforget_lookup_ifc by (rewrite ech_edual; set_solver).
    destruct (B !! edual o) as [he|] eqn:Eb.
    + rewrite (lookup_union_Some_l (filter (λ kv : cend * hentry, kv.1 = edual o) B) _ _ he) by (by apply map_lookup_filter_Some).
      rewrite lookup_union_r; [done|]. rewrite lookup_delete_ne by done. by apply not_elem_of_dom.
    + rewrite (lookup_union_r (filter (λ kv : cend * hentry, kv.1 = edual o) B)); [|apply map_lookup_filter_None; by left].
      rewrite lookup_delete_ne by done. rewrite lookup_delete_eq.
      apply lookup_union_None. split; [|done]. rewrite lookup_delete_ne by done. by apply not_elem_of_dom.
  - rewrite (lookup_union_r (filter (λ kv : cend * hentry, kv.1 = edual o) B)).
    2:{ apply map_lookup_filter_None. right. intros x _ E. simpl in E. done. }
    rewrite !lookup_delete_ne by congruence.
    assert (ech k ∉ K ∖ {[ech o]} ↔ ech k ∉ K) as Ek.
    { assert (ech k ≠ ech o) as Nk.
      { intros E. destruct (ech_eq _ _ E) as [E'|E']; [apply Nk1; by symmetry|]. apply Nk2. by rewrite E', edual_edual. }
      set_solver. }
    rewrite !lookup_hforget, !lookup_union. rewrite lookup_delete_ne by congruence.
    destruct (A !! k), (B !! k); simpl; try done;
      repeat (case_decide; try done); exfalso; tauto.
Qed.

Section offers.
  #[local] Set Default Proof Using "All".
  Context (κ : ctable) (cm : option mode) (n : Ix) (W1 : world) (T TA TB : ty) (X : mprel).
  Context (ΞA ΞB : held) (ΣA ΣCA ΣB ΣDB : senv) (qA qB : config).
  Context (Hn : olt ozero n) (HTA : tfree TA).
  Context (HA : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X W1 ΞA TA qA).
  Context (Hm : hconn cm ΞA qA ΞB qB ΣA ΣCA ΣB ΣDB).
  Context (hokB : ∀ N, cm = Some N → hok TB qB ΞB).
  Context (Comp : ∀ c ΞA' qA' ΣA' ΣCA' ΣB' ΣDB', mat_cost_P n c (Pm κ cm) X W1 ΞA' TA qA' →
     hconn cm ΞA' qA' ΞB qB ΣA' ΣCA' ΣB' ΣDB' →
     mat_cost_P n c (Pm κ cm) (Pm κ cm n) W1 (hforget (chans_of ΣCA') (ΞA' ∪ ΞB)) T (qconn qA' qB (chans_of ΣCA'))).
  Context (CompL : ∀ j ΞA' qA' ΣA' ΣCA' ΣB' ΣDB', olt j n → Pm κ cm j W1 ΞA' TA qA' →
     hconn cm ΞA' qA' ΞB qB ΣA' ΣCA' ΣB' ΣDB' →
     Pm κ cm j W1 (hforget (chans_of ΣCA') (ΞA' ∪ ΞB)) T (qconn qA' qB (chans_of ΣCA'))).
  Local Abbreviation K := (chans_of ΣCA).
  Local Abbreviation qc := (qconn qA qB (chans_of ΣCA)).

  Local Lemma Hc : conn ΣA ΣCA qA.1 ΣB ΣDB qB.1.
  Proof. exact (hc_conn _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma EA : mproj (hifc qA.1 ΞA) = ΣA ∪ ΣCA.
  Proof. exact (hc_E1 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma EB : mproj (hifc qB.1 ΞB) = ΣB ∪ ΣDB.
  Proof. exact (hc_E2 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma HMd : qA.2 ##ₘ qB.2.
  Proof. exact (hc_M _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma Hdis : dom ΞA ## dom ΞB.
  Proof. exact (hc_disj _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma Ec : mproj (hifc qc.1 (ΞA ∪ ΞB)) = ΣA ∪ ΣB.
  Proof. exact (hc_iface _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma Ecf : mproj (hifc qc.1 (hforget K (ΞA ∪ ΞB))) = ΣA ∪ ΣB.
  Proof. exact (hc_iface_f _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma hcutA N : cm = Some N → hcut K ΞA ΞB.
  Proof. intros Hcm. pose proof (hc_cut _ _ _ _ _ _ _ _ _ Hm) as H. by rewrite Hcm in H. Qed.
  Local Lemma hokA N : cm = Some N → hok TA qA ΞA.
  Proof. intros Hcm. pose proof HA as (_ & _ & H & _). by rewrite Hcm in H. Qed.

  (** The other side's entries have other holders. *)
  Local Lemma othB N i : cm = Some N → i ∈ dom qA.2 → ∀ o he, ΞB !! o = Some he → he.1 ∉ ({[i]} : gset nat).
  Proof.
    intros Hcm Hi o [t en] E Ht. apply elem_of_singleton in Ht. simpl in Ht. subst t.
    pose proof (hk_thread (hokB N Hcm) o i en E) as Hs. apply elem_of_dom in Hs.
    pose proof HMd as HM. apply map_disjoint_dom in HM. by apply (HM i).
  Qed.

  Local Lemma lkA o sx fm : hifc qA.1 ΞA !! o = Some (sx, fm) → (ΣA ∪ ΣCA) !! o = Some sx.
  Proof. intros H. rewrite <-EA. unfold mproj. by rewrite lookup_fmap, H. Qed.

  (** An interface end of the side is one of the composite with the same entry. *)
  Local Lemma hifc_lk o en : hifc qA.1 ΞA !! o = Some en → ech o ∉ qc.1 → hifc qc.1 (hforget K (ΞA ∪ ΞB)) !! o = Some en.
  Proof.
    intros H Ho. rewrite hifc_hforget by (simpl; clear; set_solver).
    unfold hifc in H |- *. apply map_lookup_filter_Some in H as [H _].
    apply map_lookup_filter_Some. split; [|done].
    unfold hview in H |- *. rewrite lookup_fmap in H |- *. rewrite lookup_union.
    destruct (ΞA !! o) as [he|] eqn:E; [|done]. simpl in H |- *.
    destruct (ΞB !! o) eqn:E'; [|done]. exfalso. apply (Hdis o); by eapply elem_of_dom_2.
  Qed.

  Local Lemma not_K o sx fm : hifc qA.1 ΞA !! o = Some (sx, fm) → ech o ∉ qc.1 → ΣA !! o = Some sx ∧ o ∈ dom ΣA.
  Proof.
    intros H Ho. pose proof (lkA _ _ _ H) as L. destruct (lookup_1C _ _ _ _ L) as [[A B]|[A B]]; [done|].
    exfalso. apply Ho. simpl. apply elem_of_union_r. by apply elem_of_chans_of.
  Qed.

  Local Lemma sub_off i σ e e' : qA.2 !! i = Some e → tstep e (LSess σ) e' → subjs σ ## qc.1 →
    istep qA (EvOffer i σ) (qA.1 ∖ sentc σ, <[i := e']> qA.2).
  Proof.
    intros Hi He Hs. rewrite (surjective_pairing qA) at 1. eapply p_act_session; [exact Hi|exact He|].
    simpl in Hs. clear -Hs. set_solver.
  Qed.

  Local Lemma side_A i e : (qA.2 ∪ qB.2) !! i = Some e → i ∈ dom qA.2 → qA.2 !! i = Some e.
  Proof.
    intros H Hi. apply lookup_union_Some_raw in H as [H|[Hn' H]]; [done|].
    exfalso. apply elem_of_dom in Hi as [? ?]. congruence.
  Qed.

  Local Lemma qc_ins i e' (C : gset chan) : C = qA.1 →
    (qc.1, <[i := e']> qc.2) = qconn (C, <[i := e']> qA.2) qB K.
  Proof. intros ->. unfold qconn. simpl. by rewrite insert_union_l. Qed.

  (** The cut channels are not restricted in side A or side B, and side B
      holds no end of a restricted channel of side A. *)
  Local Lemma K_notA o : ech o ∈ K → ech o ∉ qA.1.
  Proof.
    intros Ho. apply chans_of_elem in Ho as (u & Hu & Eu). pose proof (cls_C _ _ _ _ _ _ Hc u Hu) as P.
    rewrite <-Eu. tauto.
  Qed.
  Local Lemma K_notB o : ech o ∈ K → ech o ∉ qB.1.
  Proof.
    intros Ho. apply chans_of_elem in Ho as (u & Hu & Eu). pose proof (cls_C _ _ _ _ _ _ Hc u Hu) as P.
    rewrite <-Eu. tauto.
  Qed.
  Local Lemma K_disj : K ## qA.1 ∪ qB.1.
  Proof.
    intros c H1 H2. apply elem_of_union in H2 as [H2|H2];
      [apply (K_notA (EPos c))|apply (K_notB (EPos c))]; done.
  Qed.
  Local Lemma B_notA o : o ∈ dom ΞB → ech o ∉ qA.1.
  Proof.
    intros Ho A. pose proof Hc as [_ _ _ _ _ _ _ _ _ HCC HC1 _].
    destruct (hc_ch2 _ _ _ _ _ _ _ _ _ Hm o Ho) as [B|[B|B]]; clear -A B HCC HC1; set_solver.
  Qed.
  Local Lemma A_notB o : o ∈ dom ΞA → ech o ∉ qB.1.
  Proof.
    intros Ho A. pose proof Hc as [_ _ _ _ _ _ _ _ _ HCC _ HC2].
    destruct (hc_ch1 _ _ _ _ _ _ _ _ _ Hm o Ho) as [B|[B|B]]; clear -A B HCC HC2; set_solver.
  Qed.
  Local Lemma oneA o : ech o ∈ K → o ∈ dom ΞA → edual o ∈ dom ΞB.
  Proof.
    intros Ho Hd. pose proof Hc as [Hd1 Hd2 [Hcd _] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    destruct (hc_dom1 _ _ _ _ _ _ _ _ _ Hm o Hd) as [A|A]; [exfalso; by apply (K_notA o)|].
    rewrite dom_union_L, elem_of_union in A. destruct A as [A|A].
    - exfalso. apply (H1C (ech o)); [by apply elem_of_chans_of|done].
    - apply (hc_sub2 _ _ _ _ _ _ _ _ _ Hm). rewrite dom_union_L. apply elem_of_union_r. apply Hcd. by rewrite edual_edual.
  Qed.

  (** An offer of side A is an offer of the composite: frame side B, then
      forget the cut channels; a sent cut channel leaves the cut. *)
  Local Lemma offB0 N i σ ΞA' : cm = Some N → i ∈ dom qA.2 → subjs σ ## qc.1 → (∀ o w, σ ≠ SSend o w) →
    hnext qA.1 (EvOffer i σ) ΞA ΞA' → hnext qc.1 (EvOffer i σ) (hforget K (ΞA ∪ ΞB)) (hforget K (ΞA' ∪ ΞB)).
  Proof.
    intros Hcm Hi Hs Hns (Ξ0 & Hst & Hg). simpl in Hg. apply hghost_empty in Hg as <-.
    assert (hstep (qA.1 ∪ qB.1) (EvOffer i σ) (ΞA ∪ ΞB) (ΞA' ∪ ΞB)) as Hf.
    { apply (hstep_frame qA.1); [clear; set_solver|done|exact Hdis|exact (othB N i Hcm Hi)| |intros; discriminate|intros; discriminate].
      intros o Ho A. apply (B_notA o Ho). simpl in A. clear -A. set_solver. }
    exists (hforget K (ΞA' ∪ ΞB)). split; [|simpl; apply hghost_refl].
    assert (∀ o, o ∈ sends σ → ech o ∉ K) as Hoff.
    { intros o Ho Hk. apply (Hs (ech o)); [|simpl; clear -Hk; set_solver].
      destruct σ; simpl in Ho |- *; try (apply elem_of_singleton in Ho; subst; clear; set_solver).
      by apply elem_of_map_2. }
    change qc.1 with (qA.1 ∪ qB.1 ∪ K). pose proof K_disj as HK.
    apply hstep_forget_off; [done|done|exact Hns|exact Hf].
  Qed.

  (** An offered send of side A is one of the composite. A sent cut
      channel leaves the cut. *)
  Local Lemma offB_snd N i o Mw ΞA' : cm = Some N → i ∈ dom qA.2 → ech o ∉ qc.1 → hsnd qA.1 Mw i o ΞA ΞA' →
    hsnd qc.1 Mw i o (hforget K (ΞA ∪ ΞB)) (hforget (K ∖ mchans Mw) (ΞA' ∪ ΞB)).
  Proof.
    intros Hcm Hi Ho Hst.
    assert (hsnd (qA.1 ∪ qB.1) Mw i o (ΞA ∪ ΞB) (ΞA' ∪ ΞB)) as Hf.
    { apply (hsnd_frame qA.1); [clear; set_solver|done|exact Hdis| |].
      - intros o' he E Eq. apply (othB N i Hcm Hi o' he E). rewrite Eq. clear. set_solver.
      - intros o' Ho' A. by apply (B_notA o' Ho'). }
    assert (ech o ∉ K) as HoK by (intros Hk; apply Ho; change qc.1 with (qA.1 ∪ qB.1 ∪ K); clear -Hk; set_solver).
    change qc.1 with (qA.1 ∪ qB.1 ∪ K). pose proof K_disj as HK.
    apply hsnd_forget; [done|done| |exact Hf].
    destruct Hst as (S0 & x & a & m & ξ & U & S & Ξ1 & Ξ2 & _ & _ & Hw & _).
    intros e he E Hk Hc' Hf'. apply lookup_union_Some_raw in E as [E|[E0 E]].
    - exfalso. apply ech_mchans in Hc' as [A|A]; [done|].
      pose proof (oneA e Hk (elem_of_dom_2 _ _ _ E)) as DB.
      destruct (Hw _ A) as [B|[_ B]].
      + apply (Hdis (edual e)); [exact (holds_dom _ _ _ B)|done].
      + rewrite ech_edual in B. by apply (K_notA e).
    - pose proof (hk_cap (hokB N Hcm) e he.2 ltac:(by rewrite lookup_hview, E)) as (_ & C1 & C2). done.
  Qed.

  Local Lemma hcut_off N i σ ΞA' : cm = Some N → hnext qA.1 (EvOffer i σ) ΞA ΞA' → subjs σ ## qc.1 →
    hcut K ΞA' ΞB.
  Proof.
    intros Hcm Hnx Hs. apply (hcut_shD K ΞA ΞA' ΞB); [|exact (hcutA N Hcm)].
    apply (off_shD qA.1 i σ); [done| |exact K_notA]. intros o Ho Hk. apply (Hs (ech o)); [|simpl; clear -Hk; set_solver].
    destruct σ; simpl in Ho |- *; try (apply elem_of_singleton in Ho; subst; clear; set_solver).
    by apply elem_of_map_2.
  Qed.

  (** An end of A whose dual end is held by B is a cut end. *)
  Local Lemma cut_of o : o ∈ dom ΞA → edual o ∈ dom ΞB → ech o ∈ K.
  Proof.
    intros DA DB. destruct (decide (ech o ∈ K)) as [|NK]; [done|exfalso].
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    destruct (hc_ch1 _ _ _ _ _ _ _ _ _ Hm o DA) as [A|[A|A]]; [| |done];
      destruct (hc_ch2 _ _ _ _ _ _ _ _ _ Hm (edual o) DB) as [B|[B|B]]; rewrite ech_edual in B;
      clear -A B NK HCC HC1 HC2 H12 H1C H2C; set_solver.
  Qed.

  (** Q-Close of the composite. *)
  Lemma off_close i o q' : istep qc (EvOffer i (SClose o)) q' → i ∈ dom qA.2 →
    mq_close κ cm n (Pm κ cm) (Pm κ cm n) W1 (hforget K (ΞA ∪ ΞB)) T qc i o q'.
  Proof.
    intros Hst HiA. destruct (off_inv _ _ _ _ Hst) as (e & e' & Hi & He & Hsub & ->).
    apply side_A in Hi; [|done]. pose proof (sub_off _ _ _ _ Hi He Hsub) as HstA.
    assert (ech o ∉ qc.1) as Ho by (simpl in Hsub; clear -Hsub; set_solver).
    pose proof HA as (_ & _ & _ & (_ & _ & _ & CA & _)).
    destruct (CA i o _ HstA) as (S0 & x & fm & ΞA' & Lo & Uo & Hif & Hnx & A).
    cbn [sentc] in Hif, A |- *. rewrite ?difference_empty_L in Hif, A |- *. cbn [fst] in Hif.
    destruct (not_K _ _ _ Lo Ho) as [LoA Do].
    pose proof (cls_1 _ _ _ _ _ _ Hc o Do) as (B1 & B2 & B3 & _).
    assert (hconn cm ΞA' (qA.1, <[i := e']> qA.2) ΞB qB (delete o ΣA) ΣCA ΣB ΣDB) as Hc'.
    { split_and!.
      - change (mproj (hifc qA.1 ΞA') = delete o ΣA ∪ ΣCA). rewrite Hif, EA, delete_union, (delete_id ΣCA o); [done|by apply not_elem_of_dom].
      - exact EB.
      - simpl. apply map_disjoint_dom. rewrite dom_insert_L. pose proof HMd as HM. apply map_disjoint_dom in HM.
        apply elem_of_dom_2 in Hi. clear -HM Hi. set_solver.
      - apply conn_del_iface1, Hc.
      - apply cnt_intro. intros N Hcm. exact (hcut_off N i _ ΞA' Hcm (cnt_elim _ _ _ Hcm Hnx) Hsub). }
    exists S0, x, fm, (hforget K (ΞA' ∪ ΞB)). split_and!.
    - by apply hifc_lk.
    - done.
    - rewrite (qc_ins i e' qA.1 eq_refl), (hc_iface_f _ _ _ _ _ _ _ _ _ Hc'), Ecf.
      rewrite delete_union, (delete_id ΣB o); [done|by apply not_elem_of_dom].
    - apply cnt_intro. intros N Hcm. apply (offB0 N i); [done|done|exact Hsub|intros ? ? [=]|exact (cnt_elim _ _ _ Hcm Hnx)].
    - rewrite (qc_ins i e' qA.1 eq_refl). exact (Comp _ _ _ _ _ _ _ A Hc').
  Qed.


  (** Q-Discard of the composite. A restricted end of side A releases a
      channel of A, a free end leaves the interface, and a cut end
      releases a cut channel, whose other end joins the interface of side
      B. *)
  Lemma off_discard i o q' : istep qc (EvSolo i (LDiscard o) PickNone) q' → i ∈ dom qA.2 →
    mq_discard κ cm n (Pm κ cm) (Pm κ cm n) W1 (hforget K (ΞA ∪ ΞB)) T qc i o q'.
  Proof.
    intros Hst HiA. destruct (dis_inv _ _ _ _ _ Hst) as (e & e' & Hi & He & ->).
    apply side_A in Hi; [|done].
    assert (istep qA (EvSolo i (LDiscard o) PickNone) (qA.1 ∖ {[ech o]}, <[i := e']> qA.2)) as HstA.
    { rewrite (surjective_pairing qA) at 1. eapply p_act_discard; [exact Hi|exact He]. }
    pose proof HA as (_ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & CD)).
    destruct (CD i o _ HstA) as (A0 & ΞA' & Hdi & Hnx & A).
    pose proof Hc as [Hd1 Hd2 [Hcd Hct] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof K_disj as HKd. pose proof EA as EA0. pose proof EB as EB0.
    assert (∀ N, cm = Some N → ∀ o' he, ΞB !! o' = Some he → he.1 ∉ ev_parts (EvSolo i (LDiscard o) PickNone)) as Hoth.
    { intros N Hcm. exact (othB N i Hcm HiA). }
    assert (ev_tau (EvSolo i (LDiscard o) PickNone)) as Hτ by done.
    assert (qA.2 ##ₘ qB.2 → <[i := e']> qA.2 ##ₘ qB.2) as HMi.
    { intros HM. apply map_disjoint_dom. rewrite dom_insert_L. apply map_disjoint_dom in HM.
      apply elem_of_dom_2 in Hi. clear -HM Hi. set_solver. }
    destruct A0 as [HoA|(S0 & x & fm & Lo & Hid)].
    - (* a restricted end of side A *)
      destruct Hdi as (Σo & Hdo & Hno & Hidl & EΣ'). cbn [fst] in EΣ'.
      assert (o ∉ dom (ΣA ∪ ΣCA)) as NoA.
      { intros D. apply (HC1 (ech o) HoA). rewrite dom_union_L in D. apply elem_of_union in D as [D|D];
          [apply elem_of_union_l, elem_of_union_l|apply elem_of_union_r]; by apply elem_of_chans_of. }
      assert (o ∉ dom ΣB) as NoB.
      { intros D. apply (HC1 (ech o) HoA). apply elem_of_union_l, elem_of_union_r. by apply elem_of_chans_of. }
      assert (hconn cm ΞA' (qA.1 ∖ {[ech o]}, <[i := e']> qA.2) ΞB qB (Σo ∪ ΣA) ΣCA ΣB ΣDB) as Hc'.
      { split_and!.
        - change (mproj (hifc (qA.1 ∖ {[ech o]}) ΞA') = Σo ∪ ΣA ∪ ΣCA). rewrite EΣ', EA0.
          rewrite (delete_id (ΣA ∪ ΣCA) o) by (by apply not_elem_of_dom). apply map_union_assoc.
        - exact EB0.
        - simpl. apply HMi, HMd.
        - simpl. by apply conn_release_loc.
        - apply cnt_intro. intros N Hcm. apply (hcut_shD K ΞA ΞA' ΞB); [|exact (hcutA N Hcm)].
          apply (tau_shD TA qA ΞA _ _ ΞA' K (hokA N Hcm) HstA Hτ (cnt_elim _ _ _ Hcm Hnx)); [clear -HKd; set_solver|simpl; clear -HKd; set_solver|intros; discriminate]. }
      split; [left; simpl; clear -HoA; set_solver|].
      exists (hforget K (ΞA' ∪ ΞB)). split_and!.
      + exists Σo. split_and!; [done|intros Hnn; exfalso; apply Hnn; simpl; clear -HoA; set_solver|done|].
        assert (qconn (qA.1 ∖ {[ech o]}, <[i := e']> qA.2) qB K = (qc.1 ∖ {[ech o]}, <[i := e']> qc.2)) as Eq'.
        { unfold qconn. simpl. f_equal; [clear -HoA HKd HCC; set_solver|by rewrite insert_union_l]. }
        rewrite <-Eq', (hc_iface_f _ _ _ _ _ _ _ _ _ Hc'), Ecf.
        rewrite (delete_id (ΣA ∪ ΣB) o); [symmetry; apply map_union_assoc|]. apply lookup_union_None.
        split; apply not_elem_of_dom; [|done]. intros D. apply NoA. rewrite dom_union_L. set_solver.
      + apply cnt_intro. intros N Hcm. change qc.1 with (qA.1 ∪ qB.1 ∪ K).
        apply (hnext_forget (qA.1 ∪ qB.1) K); [done|simpl; intros Hk; exact (K_notA o Hk HoA)|intros ? ? [=]|simpl; clear -HKd; set_solver|].
        apply (hnext_frame qA.1); [clear; set_solver|exact (cnt_elim _ _ _ Hcm Hnx)|exact Hdis|exact (Hoth N Hcm)| |intros; discriminate|].
        * intros k Hk Z. apply (B_notA k Hk). simpl in Z. clear -Z. set_solver.
        * intros i0 o0 π0 E. injection E as <- <- <-. split; [clear -HoA; set_solver|].
          intros D. by apply (B_notA o D).
      + assert (qconn (qA.1 ∖ {[ech o]}, <[i := e']> qA.2) qB K = (qc.1 ∖ {[ech o]}, <[i := e']> qc.2)) as Eq'.
        { unfold qconn. simpl. f_equal; [clear -HoA HKd HCC; set_solver|by rewrite insert_union_l]. }
        rewrite <-Eq'. exact (Comp _ _ _ _ _ _ _ A Hc').
    - pose proof Lo as Lo'. apply lookup_hifc_Some in Lo' as [HnA [t LoΞ]].
      assert (o ∈ dom ΞA) as DoA by (by eapply elem_of_dom_2).
      assert (ech o ∉ qB.1) as HnB by (by apply A_notB).
      assert (qA.1 ∖ {[ech o]} = qA.1) as EqA by (clear -HnA; set_solver).
      destruct Hdi as (Σo & Hdo & Hno & Hidl & EΣ'). cbn [fst] in EΣ'. rewrite (Hno HnA), (left_id_L ∅ (∪)) in EΣ'.
      rewrite EqA in EΣ', HstA, A.
      destruct (decide (ech o ∈ K)) as [HoK|HoK].
      + (* a cut end *)
        pose proof (lkA _ _ _ Lo) as LoC.
        assert (ΣCA !! o = Some (S0, x)) as LoC'.
        { apply lookup_union_Some_raw in LoC as [LoC|[_ LoC]]; [|done].
          exfalso. apply (H1C (ech o)); [apply elem_of_chans_of; by eapply elem_of_dom_2|done]. }
        assert (o ∈ dom ΣCA) as DoC by (by eapply elem_of_dom_2).
        destruct (Hct _ _ _ LoC') as (S' & LoD & Hsd).
        pose proof (cls_C _ _ _ _ _ _ Hc o DoC) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
        assert (idle S') as Hid' by (by apply (idle_sdual _ _ Hsd)).
        set (v := (S', x‾)). set (K' := K ∖ {[ech o]}).
        assert (chans_of (delete o ΣCA) = K') as EK by (by apply chans_of_delete_pf).
        assert (hconn cm ΞA' (qA.1, <[i := e']> qA.2) ΞB qB ΣA (delete o ΣCA) (<[edual o := v]> ΣB) (delete (edual o) ΣDB)) as Hc'.
        { split_and!.
          - change (mproj (hifc qA.1 ΞA') = ΣA ∪ delete o ΣCA). rewrite EΣ', EA0, delete_union.
            rewrite (delete_id ΣA o); [done|by apply not_elem_of_dom].
          - rewrite EB0. apply map_eq. intros k. destruct (decide (k = edual o)) as [->|Nk].
            + rewrite (lookup_union_Some_l (<[edual o := v]> ΣB) _ _ v) by apply lookup_insert_eq.
              rewrite lookup_union_r; [exact LoD|by apply not_elem_of_dom].
            + rewrite !lookup_union, lookup_insert_ne, lookup_delete_ne by congruence. done.
          - simpl. apply HMi, HMd.
          - simpl. by apply conn_release_cut.
          - apply cnt_intro. intros N Hcm. rewrite EK. apply (hcut_shD K' ΞA ΞA' ΞB).
            + apply (tau_shD TA qA ΞA _ _ ΞA' K' (hokA N Hcm) HstA Hτ (cnt_elim _ _ _ Hcm Hnx)); [clear -HKd; subst K'; set_solver|simpl; clear -HKd; subst K'; set_solver|intros; discriminate].
            + apply (hcut_mono K K'); [subst K'; clear; set_solver|exact (hcutA N Hcm)]. }
        assert (qconn (qA.1, <[i := e']> qA.2) qB (chans_of (delete o ΣCA)) = (qc.1 ∖ {[ech o]}, <[i := e']> qc.2)) as Eq'.
        { rewrite EK. unfold qconn. simpl. subst K'. f_equal; [clear -HnA HnB HoK; set_solver|by rewrite insert_union_l]. }
        split; [left; simpl; clear -HoK; set_solver|].
        exists (hforget (chans_of (delete o ΣCA)) (ΞA' ∪ ΞB)). split_and!.
        * exists {[edual o := v]}. split_and!.
          -- by rewrite dom_singleton_L.
          -- intros Hnn. exfalso. apply Hnn. simpl. clear -HoK. set_solver.
          -- intros k y Hy. apply lookup_singleton_Some in Hy as [_ <-]. done.
          -- rewrite <-Eq', (hc_iface_f _ _ _ _ _ _ _ _ _ Hc'), Ecf.
             rewrite (delete_id (ΣA ∪ ΣB) o) by (apply lookup_union_None; split; by apply not_elem_of_dom).
             rewrite insert_union_singleton_l, map_union_assoc, (map_union_comm ΣA {[edual o := v]}), <-map_union_assoc; [done|].
             apply map_disjoint_singleton_r. by apply not_elem_of_dom.
        * apply cnt_intro. intros N Hcm. rewrite EK.
          destruct (cnt_elim _ _ _ Hcm Hnx) as (Ξ0 & Hs0 & Hg0). simpl in Hs0.
          destruct Hs0 as (Ξo & _ & Hno0 & _ & ->). rewrite (Hno0 HnA), decide_False, (left_id_L ∅ (∪)) in Hg0 by done.
          assert (ΞB !! o = None) as HBo by (apply not_elem_of_dom; intros D; by apply (Hdis o)).
          assert (edual o ∉ dom ΞA) as HAe.
          { intros D. apply (Hdis (edual o)); [done|]. apply (hc_sub2 _ _ _ _ _ _ _ _ _ Hm). rewrite dom_union_L.
            apply elem_of_union_r. apply Hcd. by rewrite edual_edual. }
          exists (hforget K' (delete o ΞA ∪ ΞB)). split.
          -- exists (filter (λ kv : cend * hentry, kv.1 = edual o) ΞB). split_and!.
             ++ intros k Hk. apply elem_of_dom in Hk as [he Hk]. apply map_lookup_filter_Some in Hk as [_ Hk].
                simpl in Hk. subst k. clear. set_solver.
             ++ intros Hnn. exfalso. apply Hnn. simpl. clear -HoK. set_solver.
             ++ intros k he Hk. apply map_lookup_filter_Some in Hk as [Hk Ek]. simpl in Ek. subst k.
                apply (mpairi_idle_l (t, ((S0, x), fm)).2 he.2); [exact (hcutA N Hcm o _ he HoK LoΞ Hk)|exact Hid].
             ++ rewrite decide_True by (simpl; clear -HoK; set_solver). subst K'.
                apply hforget_release; [done|by apply not_elem_of_dom|done].
          -- simpl. apply (hghost_mono (qA.1 ∖ {[ech o]})); [clear; set_solver|].
             apply hghost_hforget; [subst K'; clear -HKd; set_solver|]. apply hghost_frame; [exact Hg0|].
             intros k Hk Z. apply (B_notA k Hk). clear -Z. set_solver.
        * rewrite <-Eq'. exact (Comp _ _ _ _ _ _ _ A Hc').
      + (* a free end *)
        assert (ech o ∉ qc.1) as Hoc by (simpl; clear -HnA HnB HoK; set_solver).
        destruct (not_K _ _ _ Lo Hoc) as [LoA DoA'].
        assert (o ∉ dom ΣCA) as NoC.
        { intros D. apply HoK. by apply elem_of_chans_of. }
        assert (hconn cm ΞA' (qA.1, <[i := e']> qA.2) ΞB qB (delete o ΣA) ΣCA ΣB ΣDB) as Hc'.
        { split_and!.
          - change (mproj (hifc qA.1 ΞA') = delete o ΣA ∪ ΣCA). rewrite EΣ', EA0, delete_union.
            rewrite (delete_id ΣCA o); [done|by apply not_elem_of_dom].
          - exact EB0.
          - simpl. apply HMi, HMd.
          - apply conn_del_iface1, Hc.
          - apply cnt_intro. intros N Hcm. apply (hcut_shD K ΞA ΞA' ΞB); [|exact (hcutA N Hcm)].
            apply (tau_shD TA qA ΞA _ _ ΞA' K (hokA N Hcm) HstA Hτ (cnt_elim _ _ _ Hcm Hnx)); [clear -HKd; set_solver|simpl; clear -HKd; set_solver|intros; discriminate]. }
        assert (qconn (qA.1, <[i := e']> qA.2) qB K = (qc.1 ∖ {[ech o]}, <[i := e']> qc.2)) as Eq'.
        { unfold qconn. simpl. f_equal; [clear -Hoc; set_solver|by rewrite insert_union_l]. }
        split; [right; exists S0, x, fm; split; [by apply hifc_lk|done]|].
        exists (hforget K (ΞA' ∪ ΞB)). split_and!.
        * exists ∅. split_and!; [by rewrite dom_empty_L|done|by intros ? ? ?|].
          rewrite <-Eq', (hc_iface_f _ _ _ _ _ _ _ _ _ Hc'), Ecf, (left_id_L ∅ (∪)), delete_union.
          rewrite (delete_id ΣB o); [done|]. apply not_elem_of_dom. pose proof (cls_1 _ _ _ _ _ _ Hc o DoA') as (_ & B2 & _). done.
        * apply cnt_intro. intros N Hcm. change qc.1 with (qA.1 ∪ qB.1 ∪ K).
          apply (hnext_forget (qA.1 ∪ qB.1) K); [done|simpl; exact HoK|intros ? ? [=]|simpl; clear -HKd; set_solver|].
          apply (hnext_frame qA.1); [clear; set_solver|exact (cnt_elim _ _ _ Hcm Hnx)|exact Hdis|exact (Hoth N Hcm)| |intros; discriminate|].
          -- intros k Hk Z. apply (B_notA k Hk). simpl in Z. clear -Z. set_solver.
          -- intros i0 o0 π0 E. injection E as <- <- <-. split; [clear -HnA HnB; set_solver|].
             intros D. by apply (Hdis o).
        * rewrite <-Eq'. exact (Comp _ _ _ _ _ _ _ A Hc').
  Qed.

  (** Q-Select and Q-Branch of the composite. *)
  Local Lemma choice_hconn i e' o ΞA' v : hifc qA.1 ΞA !! o ≠ None → ech o ∉ qc.1 → qA.2 !! i ≠ None →
    mproj (hifc qA.1 ΞA') = <[o := v]> (mproj (hifc qA.1 ΞA)) →
    cnt cm (λ _, hcut K ΞA' ΞB) →
    hconn cm ΞA' (qA.1, <[i := e']> qA.2) ΞB qB (<[o := v]> ΣA) ΣCA ΣB ΣDB.
  Proof.
    intros Lo Ho Hi Hif Hk. destruct (hifc qA.1 ΞA !! o) as [[sx fm]|] eqn:L; [|done].
    destruct (not_K _ _ _ L Ho) as [LoA Do]. split_and!.
    - change (mproj (hifc qA.1 ΞA') = <[o := v]> ΣA ∪ ΣCA). rewrite Hif, EA. by rewrite insert_union_l.
    - exact EB.
    - simpl. apply map_disjoint_dom. rewrite dom_insert_L. pose proof HMd as HM. apply map_disjoint_dom in HM.
      destruct (qA.2 !! i) eqn:Ei; [|done]. apply elem_of_dom_2 in Ei. clear -HM Ei. set_solver.
    - apply conn_retype1; [exact Hc|done].
    - exact Hk.
  Qed.

  Lemma off_select i o b q' : istep qc (EvOffer i (SSel o b)) q' → i ∈ dom qA.2 →
    mq_select κ cm n (Pm κ cm) (Pm κ cm n) W1 (hforget K (ΞA ∪ ΞB)) T qc i o b q'.
  Proof.
    intros Hst HiA. destruct (off_inv _ _ _ _ Hst) as (e & e' & Hi & He & Hsub & ->).
    apply side_A in Hi; [|done]. pose proof (sub_off _ _ _ _ Hi He Hsub) as HstA.
    assert (ech o ∉ qc.1) as Ho by (simpl in Hsub; clear -Hsub; set_solver).
    pose proof HA as (_ & _ & _ & (_ & _ & _ & _ & CA & _)).
    destruct (CA i o b _ HstA) as (S0 & x & fm & S1 & S2 & ΞA' & Lo & Uo & Hif & Hnx & A).
    cbn [sentc] in Hif, A |- *. rewrite ?difference_empty_L in Hif, A |- *. cbn [fst] in Hif.
    destruct (not_K _ _ _ Lo Ho) as [LoA Do].
    pose proof (cls_1 _ _ _ _ _ _ Hc o Do) as (B1 & B2 & B3 & _).
    pose proof (choice_hconn i e' o ΞA' (bsel b S1 S2, sel_pt x b) ltac:(by rewrite Lo) Ho ltac:(by rewrite Hi) Hif
      (cnt_intro _ _ (λ N Hcm, hcut_off N i _ ΞA' Hcm (cnt_elim _ _ _ Hcm Hnx) Hsub))) as Hc'.
    exists S0, x, fm, S1, S2, (hforget K (ΞA' ∪ ΞB)). split_and!.
    - by apply hifc_lk.
    - done.
    - rewrite (qc_ins i e' qA.1 eq_refl), (hc_iface_f _ _ _ _ _ _ _ _ _ Hc'), Ecf. by rewrite insert_union_l.
    - apply cnt_intro. intros N Hcm. apply (offB0 N i); [done|done|exact Hsub|intros ? ? [=]|exact (cnt_elim _ _ _ Hcm Hnx)].
    - rewrite (qc_ins i e' qA.1 eq_refl). exact (Comp _ _ _ _ _ _ _ A Hc').
  Qed.

  Lemma off_branch i o b q' : istep qc (EvOffer i (SBra o b)) q' → i ∈ dom qA.2 →
    mq_branch κ cm n (Pm κ cm) (Pm κ cm n) W1 (hforget K (ΞA ∪ ΞB)) T qc i o b q'.
  Proof.
    intros Hst HiA. destruct (off_inv _ _ _ _ Hst) as (e & e' & Hi & He & Hsub & ->).
    apply side_A in Hi; [|done]. pose proof (sub_off _ _ _ _ Hi He Hsub) as HstA.
    assert (ech o ∉ qc.1) as Ho by (simpl in Hsub; clear -Hsub; set_solver).
    pose proof HA as (_ & _ & _ & (_ & _ & _ & _ & _ & CA & _)).
    destruct (CA i o b _ HstA) as (S0 & x & fm & S1 & S2 & ΞA' & Lo & Uo & Hif & Hnx & A).
    cbn [sentc] in Hif, A |- *. rewrite ?difference_empty_L in Hif, A |- *. cbn [fst] in Hif.
    destruct (not_K _ _ _ Lo Ho) as [LoA Do].
    pose proof (cls_1 _ _ _ _ _ _ Hc o Do) as (B1 & B2 & B3 & _).
    pose proof (choice_hconn i e' o ΞA' (bsel b S1 S2, bra_pt x b) ltac:(by rewrite Lo) Ho ltac:(by rewrite Hi) Hif
      (cnt_intro _ _ (λ N Hcm, hcut_off N i _ ΞA' Hcm (cnt_elim _ _ _ Hcm Hnx) Hsub))) as Hc'.
    exists S0, x, fm, S1, S2, (hforget K (ΞA' ∪ ΞB)). split_and!.
    - by apply hifc_lk.
    - done.
    - rewrite (qc_ins i e' qA.1 eq_refl), (hc_iface_f _ _ _ _ _ _ _ _ _ Hc'), Ecf. by rewrite insert_union_l.
    - apply cnt_intro. intros N Hcm. apply (offB0 N i); [done|done|exact Hsub|intros ? ? [=]|exact (cnt_elim _ _ _ Hcm Hnx)].
    - rewrite (qc_ins i e' qA.1 eq_refl). exact (Comp _ _ _ _ _ _ _ A Hc').
  Qed.

  (** Q-Link of the composite. *)
  Lemma off_link i os q' : istep qc (EvOffer i (SLink os)) q' → i ∈ dom qA.2 →
    mq_link κ cm n (Pm κ cm) (Pm κ cm n) W1 (hforget K (ΞA ∪ ΞB)) T qc i os q'.
  Proof.
    intros Hst HiA. destruct (off_inv _ _ _ _ Hst) as (e & e' & Hi & He & Hsub & ->).
    apply side_A in Hi; [|done]. pose proof (sub_off _ _ _ _ Hi He Hsub) as HstA.
    pose proof HA as (_ & _ & _ & (_ & _ & _ & _ & _ & _ & CA & _)).
    destruct (CA i os _ HstA) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & ΞA' & -> & Ne & L1 & L2 & Hs12 & Hif & Hnx & A).
    cbn [sentc] in Hif, A |- *. rewrite ?difference_empty_L in Hif, A |- *. cbn [fst] in Hif.
    cbn [subjs] in Hsub. rewrite set_map_union_L, !set_map_singleton_L in Hsub.
    assert (ech o1 ∉ qc.1) as Ho1 by (intros H; apply (Hsub (ech o1)); [apply elem_of_union; left; apply elem_of_singleton; done|exact H]).
    assert (ech o2 ∉ qc.1) as Ho2 by (intros H; apply (Hsub (ech o2)); [apply elem_of_union; right; apply elem_of_singleton; done|exact H]).
    destruct (not_K _ _ _ L1 Ho1) as [L1A D1]. destruct (not_K _ _ _ L2 Ho2) as [L2A D2].
    pose proof (cls_1 _ _ _ _ _ _ Hc o1 D1) as (B1 & B2 & B3 & _).
    pose proof (cls_1 _ _ _ _ _ _ Hc o2 D2) as (B1' & B2' & B3' & _).
    assert (hconn cm ΞA' (qA.1, <[i := e']> qA.2) ΞB qB (delete o1 (delete o2 ΣA)) ΣCA ΣB ΣDB) as Hc'.
    { split_and!.
      - change (mproj (hifc qA.1 ΞA') = delete o1 (delete o2 ΣA) ∪ ΣCA). rewrite Hif, EA, !delete_union, (delete_id ΣCA o2), (delete_id ΣCA o1);
          [done|by apply not_elem_of_dom|by apply not_elem_of_dom].
      - exact EB.
      - simpl. apply map_disjoint_dom. rewrite dom_insert_L. pose proof HMd as HM. apply map_disjoint_dom in HM.
        apply elem_of_dom_2 in Hi. clear -HM Hi. set_solver.
      - apply conn_del_iface1, conn_del_iface1, Hc.
      - apply cnt_intro. intros N Hcm. apply (hcut_off N i _ ΞA' Hcm (cnt_elim _ _ _ Hcm Hnx)).
        simpl. rewrite set_map_union_L, !set_map_singleton_L. exact Hsub. }
    exists o1, o2, S1, S2, x, fm1, fm2, (hforget K (ΞA' ∪ ΞB)). split_and!; [done|done|by apply hifc_lk|by apply hifc_lk|done| | |].
    - rewrite (qc_ins i e' qA.1 eq_refl), (hc_iface_f _ _ _ _ _ _ _ _ _ Hc'), Ecf.
      rewrite !delete_union, (delete_id ΣB o2), (delete_id ΣB o1); [done|by apply not_elem_of_dom|by apply not_elem_of_dom].
    - apply cnt_intro. intros N Hcm. apply (offB0 N i); [done|done|simpl; rewrite set_map_union_L, !set_map_singleton_L; exact Hsub|intros ? ? [=]|exact (cnt_elim _ _ _ Hcm Hnx)].
    - rewrite (qc_ins i e' qA.1 eq_refl). exact (Comp _ _ _ _ _ _ _ A Hc').
  Qed.

  (** Q-Send of the composite. *)
  Lemma off_send i o w q' : istep qc (EvOffer i (SSend o w)) q' → i ∈ dom qA.2 →
    mq_send κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W1 (hforget K (ΞA ∪ ΞB)) T qc i o w q'.
  Proof.
    intros Hst HiA. destruct (off_inv _ _ _ _ Hst) as (e & e' & Hi & He & Hsub & ->).
    apply side_A in Hi; [|done]. pose proof (sub_off _ _ _ _ Hi He Hsub) as HstA.
    assert (ech o ∉ qc.1) as Ho by (simpl in Hsub; clear -Hsub; set_solver).
    pose proof HA as (_ & _ & _ & (_ & SA & _)).
    destruct (SA i o w _ HstA) as (S0 & x & fm & m & U & S & Ψv1 & Ψr1 & Θe1 & Σe1 & Ψout & ΞA' & Lo & Uo & Dvr & Edel
      & HΘ1 & Hss & HΨo & Hif & Hcnt & AV & AP).
    pose proof (send_exact_hifc _ _ _ _ _ _ _ Edel HΨo HΘ1) as HΘx.
    rewrite (sscope_set _ _ _ _ HΘx) in Hif, AP. cbn [fst] in Hif.
    destruct (not_K _ _ _ Lo Ho) as [LoA Do].
    pose proof (cls_1 _ _ _ _ _ _ Hc o Do) as (B1 & B2 & B3 & B4 & B5 & _).
    assert (dom Ψout = dom (mproj Ψv1) ∪ dom Θe1) as HM by (by rewrite <-dom_union_L, <-HΨo, dom_mproj).
    assert (∀ o', o' ∈ dom Θe1 → ech o' ∈ qA.1) as HΘe by (intros o' Ho'; by apply HΘ1).
    assert (delete o (ΣA ∪ ΣCA) = mproj Ψv1 ∪ mproj Ψr1) as Edel' by (by rewrite <-EA, <-mproj_delete, Edel, mproj_union).
    rewrite EA in Hss.
    pose proof (proj1 (mdisj _ _) Dvr) as Dvr'.
    set (vo := (S, x⁺)).
    pose proof (snd_moved ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo (dom Ψout) HΘx HM) as [HΘ HM'].
    pose proof (snd_chans ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hch.
    pose proof (snd_conn ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hcn.
    pose proof (snd_iface ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hifc.
    pose proof (snd_vr ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hvr.
    pose proof (snd_del ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hdel.
    pose proof (snd_payload ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hpay.
    pose proof (snd_split ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hspl.
    set (Σc := ΣA ∪ ΣB) in *.
    set (ΣDm := filter (λ kv : cend * (sty * point), edual kv.1 ∈ dom (mproj Ψv1)) ΣDB) in *.
    set (E1 := <[o := vo]> (mproj Ψr1 ∪ Σe1)) in *.
    set (Σ' := <[o := vo]> ((fin Σc (mproj Ψr1) ∪ ΣB) ∪ (Σe1 ∪ ΣDm))) in *.
    set (ΨB := hifc qB.1 ΞB).
    assert (fin Σc (mproj ΨB) = ΣB) as FB.
    { unfold ΨB. rewrite EB. apply map_eq. intros k. apply option_eq. intros v. rewrite fin_lookup. split.
      - intros [L D]. apply lookup_union_Some_raw in L as [L|[_ L]]; [done|]. exfalso.
        pose proof (cls_D _ _ _ _ _ _ k Hc (elem_of_dom_2 _ _ _ L)) as (N1 & N2 & _).
        unfold Σc in D. rewrite dom_union_L in D. clear -D N1 N2. set_solver.
      - intros L. split; [by apply lookup_union_Some_l|]. unfold Σc. rewrite dom_union_L. apply elem_of_union_r. by eapply elem_of_dom_2. }
    set (qA' := (qA.1 ∖ mchans (dom Ψout), <[i := e']> qA.2) : config).
    assert (qA'.1 = qA.1 ∖ set_map ech (dom (mproj Ψv1) ∪ dom Θe1)) as EqA by (unfold qA', fchans; simpl; by rewrite HM).
    assert (chans_of (fout Σ' E1) ⊆ K) as HKs.
    { pose proof Hcn as [_ _ _ _ _ _ _ _ _ HCC' HC1' HC2']. clear -Hch HC1' HC2'.
      apply (sub_K qA.1 qB.1 K (set_map ech (dom (mproj Ψv1) ∪ dom Θe1))); [exact Hch| |]; clear Hch; set_solver. }
    assert (hconn cm ΞA' qA' ΞB qB (fin Σ' E1) (fout Σ' E1) (fin Σ' (ΣB ∪ ΣDB)) (fout Σ' (ΣB ∪ ΣDB))) as Hc'.
    { split_and!.
      - rewrite fin_fout. exact Hif.
      - rewrite fin_fout. exact EB.
      - unfold qA'. simpl. apply map_disjoint_dom. rewrite dom_insert_L. pose proof HMd as HMm. apply map_disjoint_dom in HMm.
        apply elem_of_dom_2 in Hi. clear -HMm Hi. set_solver.
      - rewrite EqA. exact Hcn.
      - apply cnt_intro. intros N Hcm. apply (hcut_mono K); [exact HKs|].
        destruct (cnt_elim _ _ _ Hcm Hcnt) as (_ & Hnx & _). exact (hcut_off N i _ ΞA' Hcm (hsnd_hnext _ _ _ _ w _ _ Hnx) Hsub). }
    assert (chans_of (fout Σ' E1) = K ∖ mchans (dom Ψout)) as EK'.
    { pose proof Hcn as [_ _ _ _ _ _ _ _ _ _ HC1' HC2']. pose proof K_disj as HKd.
      assert (chans_of (fout Σ' E1) ## qA.1 ∖ set_map ech (dom (mproj Ψv1) ∪ dom Θe1)) as D1 by (clear -HC1'; set_solver).
      assert (chans_of (fout Σ' E1) ## qB.1) as D2 by (clear -HC2'; set_solver).
      unfold mchans. rewrite HM. clear -Hch D1 D2 HKd.
      remember (chans_of (fout Σ' E1)) as K0 eqn:EK0. remember (set_map ech (dom (mproj Ψv1) ∪ dom Θe1)) as M0 eqn:EM0.
      remember K as KK eqn:EKK. remember qA.1 as A0 eqn:EA0. remember qB.1 as B0 eqn:EB0.
      clear EK0 EM0 EKK EA0 EB0. set_solver. }
    assert ((qc.1 ∖ mchans (dom Ψout), <[i := e']> qc.2) = qconn qA' qB (chans_of (fout Σ' E1))) as Eq'.
    { unfold qconn. simpl. f_equal.
      - unfold mchans. rewrite HM. exact Hch.
      - by rewrite insert_union_l. }
    exists S0, x, fm, m, U, S, (mfin Σc Ψv1), (mfin Σc Ψr1 ∪ mfin Σc ΨB), (fout Σc (mproj Ψv1) ∪ Θe1), (Σe1 ∪ ΣDm), Ψout, (hforget (chans_of (fout Σ' E1)) (ΞA' ∪ ΞB)).
    split_and!.
    - by apply hifc_lk.
    - done.
    - apply mdisj. rewrite mproj_union, !mproj_mfin, FB. exact Hvr.
    - rewrite hifc_hforget by (simpl; clear; set_solver). apply (msub_eq _ _ (hview (ΞA ∪ ΞB))).
      + etransitivity; [apply delete_subseteq|apply map_filter_subseteq].
      + apply hsub3; [exact Hdis| | |].
        * etransitivity; [apply map_filter_subseteq|]. etransitivity; [apply map_union_subseteq_l|]. rewrite <-Edel.
          etransitivity; [apply delete_subseteq|apply map_filter_subseteq].
        * etransitivity; [apply map_filter_subseteq|]. etransitivity; [apply map_union_subseteq_r, Dvr|]. rewrite <-Edel.
          etransitivity; [apply delete_subseteq|apply map_filter_subseteq].
        * etransitivity; [apply map_filter_subseteq|apply map_filter_subseteq].
      + rewrite mproj_delete, Ec, !mproj_union, !mproj_mfin, FB. exact Hdel.
    - intros o' Ho'. by apply HΘ in Ho' as [_ ?].
    - rewrite Ecf. exact Hspl.
    - rewrite HΨo, mproj_mfin. symmetry. exact Hpay.
    - cbn [sscope fst snd]. pose proof (send_scope_set _ _ _ HΘ) as Es. change (qA.1 ∪ qB.1 ∪ K) with qc.1 in Es. rewrite Es.
      change (qc.1 ∖ mchans (dom Ψout)) with ((qc.1 ∖ mchans (dom Ψout), <[i := e']> qc.2).1). rewrite Eq', (hc_iface_f _ _ _ _ _ _ _ _ _ Hc'), Hifc, mproj_union, !mproj_mfin, FB. done.
    - apply cnt_intro. intros N Hcm. destruct (cnt_elim _ _ _ Hcm Hcnt) as (Hso & Hnx & Hssd & Hts & Hcp & Hpi).
      assert (∀ e, e ∈ dom Ψout → holds ΞA i e ∨ (e ∉ dom ΞA ∧ ech e ∈ qA.1)) as Hw.
      { destruct Hnx as (? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & Hw0 & _). exact Hw0. }
      pose proof (hokA N Hcm) as HkA.
      assert (∀ e, e ∈ dom Ψout → ech e ∉ qB.1) as NB.
      { intros e0 He0 Hb. destruct (Hw e0 He0) as [A|[_ A]].
        - exact (A_notB e0 (holds_dom _ _ _ A) Hb).
        - pose proof Hc as [_ _ _ _ _ _ _ _ _ HCC _ _]. clear -A Hb HCC. set_solver. }
      assert (∀ e, ech e ∈ K → e ∈ dom Ψout → ∃ en, ΞA !! e = Some (i, en)) as HKe.
      { intros e0 Hk He0. destruct (Hw e0 He0) as [A|[_ A]]; [exact A|exfalso; by apply (K_notA e0)]. }
      assert (∀ e, ech e ∈ qA.1 → hforget K (ΞA ∪ ΞB) !! e = ΞA !! e) as LA.
      { intros e0 He0. rewrite hforget_lookup_ifc by (intros Z; by apply (K_notA e0)).
        rewrite lookup_union. destruct (ΞB !! e0) eqn:Eb; [exfalso; apply (B_notA e0); [by eapply elem_of_dom_2|done]|].
        by destruct (ΞA !! e0). }
      assert (∀ e, e ∈ dom Ψout → e ∈ dom Ψout) as DF by (by intros e0 D).
      split_and!.
      + apply (hsend_out_forget qA.1); [simpl; clear; set_solver|simpl; clear; set_solver|].
        intros e0 en E0 He0.
        apply lookup_union_Some_raw in E0 as [E0|[_ E0]]; [by apply Hso|]. exfalso.
        apply (othB N i Hcm HiA e0 (i, en) E0). simpl. clear. set_solver.
      + pose proof (offB_snd N i o (dom Ψout) ΞA' Hcm HiA Ho Hnx) as H. by rewrite EK'.
      + apply (snd_sub ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo); [exact Hssd|].
        intros e0 S5 y5 S6 y6 L5 L6.
        pose proof (cls_C _ _ _ _ _ _ Hc e0 (elem_of_dom_2 _ _ _ L5)) as P.
        assert (mproj (hifc qA.1 ΞA) !! e0 = Some (S5, y5)) as M1.
        { rewrite EA. apply lookup_union_Some_raw. right. split; [apply not_elem_of_dom; tauto|done]. }
        assert (mproj (hifc qB.1 ΞB) !! edual e0 = Some (S6, y6)) as M2.
        { rewrite EB. apply lookup_union_Some_raw. right. split; [apply not_elem_of_dom; tauto|done]. }
        apply lookup_mproj_Some in M1 as [fm1 M1]. apply lookup_hifc_Some in M1 as [_ [t1 M1]].
        apply lookup_mproj_Some in M2 as [fm2 M2]. apply lookup_hifc_Some in M2 as [_ [t2 M2]].
        destruct (hcutA N Hcm e0 _ _ ltac:(apply elem_of_chans_of; by eapply elem_of_dom_2) M1 M2) as [[_ Hp]|[I1 I2]];
          [exact Hp|apply ssub_idle; [by apply idle_dual_f|done]].
      + intros e0 en en' Hq D0 E0 E0'. pose proof (DF e0 (elem_of_dom_2 _ _ _ E0)) as F0.
        simpl in Hq. apply elem_of_union in Hq as [Hq|Hq]; [apply elem_of_union in Hq as [Hq|Hq]|].
        * assert (e0 ∈ dom ΞA) as DA.
          { apply elem_of_dom in D0 as [h0 H0]. rewrite LA in H0 by done. by eapply elem_of_dom_2. }
          assert (hview (hforget (chans_of (fout Σ' E1)) (ΞA' ∪ ΞB)) !! edual e0 = hview ΞA' !! edual e0) as Ev.
          { rewrite !lookup_hview, hforget_lookup_ifc.
            - rewrite lookup_union. destruct (ΞB !! edual e0) eqn:Eb.
              + exfalso. apply (B_notA (edual e0)); [by eapply elem_of_dom_2|by rewrite ech_edual].
              + by destruct (ΞA' !! edual e0).
            - rewrite ech_edual, EK'. intros Z. apply (K_notA e0); [clear -Z; set_solver|done]. }
          apply (Hts e0 en en' Hq DA E0). rewrite lookup_union in E0' |- *. by rewrite <-Ev.
        * exfalso. by apply (NB e0 F0).
        * destruct (HKe e0 Hq F0) as [ena Ea].
          pose proof (oneA e0 Hq (elem_of_dom_2 _ _ _ Ea)) as [heb Eb]%elem_of_dom.
          assert (¬ idle ena.1.1) as Hl.
          { intros Hid. apply elem_of_dom in D0 as [h0 H0].
            rewrite lookup_hforget, (lookup_union_Some_l _ _ _ _ Ea) in H0. simpl in H0.
            by rewrite decide_True, decide_True in H0. }
          destruct (Hso e0 ena Ea F0) as (S7 & a7 & E7 & _ & _). rewrite E0 in E7. injection E7 as ->. simpl.
          assert (hview (hforget (chans_of (fout Σ' E1)) (ΞA' ∪ ΞB)) !! edual e0 = Some heb.2) as Ev.
          { rewrite lookup_hview, hforget_lookup_ifc.
            - rewrite (lookup_union_Some_r ΞA' ΞB _ heb); [done| |done].
              apply map_disjoint_dom, (hc_disj _ _ _ _ _ _ _ _ _ Hc').
            - rewrite ech_edual, EK'. intros Z. apply elem_of_difference in Z as [_ Z]. apply Z.
              unfold mchans. by apply (elem_of_map_2 ech (dom Ψout) e0). }
          assert (en' = heb.2) as ->.
          { rewrite lookup_union, Ev in E0'. destruct (Ψout !! edual e0); simpl in E0'; by injection E0' as <-. }
          destruct (mpairi_live _ _ (hcutA N Hcm e0 _ _ Hq Ea Eb) Hl) as [Ht _]. exact Ht.
      + intros e0 en Hq D0 E0. pose proof (DF e0 (elem_of_dom_2 _ _ _ E0)) as F0.
        simpl in Hq. apply elem_of_union in Hq as [Hq|Hq]; [apply elem_of_union in Hq as [Hq|Hq]|].
        * apply (Hcp e0 en Hq); [|done]. intros DA. apply D0. apply elem_of_dom. rewrite LA by done. by apply elem_of_dom.
        * exfalso. by apply (NB e0 F0).
        * destruct (HKe e0 Hq F0) as [ena Ea].
          destruct (Hso e0 ena Ea F0) as (S7 & a7 & E7 & _ & H7). rewrite E0 in E7. injection E7 as ->. simpl.
          pose proof (hk_cap HkA e0 ena ltac:(by rewrite lookup_hview, Ea)) as (_ & C1 & C2).
          split; [|done]. destruct H7 as [[_ H7]|H7]; [done|]. eapply fle_trans; [by apply flt_fle|done].
      + intros e0 en Hq D0 E0. pose proof (DF e0 (elem_of_dom_2 _ _ _ E0)) as F0.
        simpl in Hq. apply elem_of_union in Hq as [Hq|Hq]; [apply elem_of_union in Hq as [Hq|Hq]|].
        * assert (e0 ∉ dom ΞA) as DA'.
          { intros DA. apply D0. apply elem_of_dom. rewrite LA by done. by apply elem_of_dom. }
          destruct (Hpi e0 en Hq DA' E0) as [Ii|Tp]; [by left|right].
          intros en' E0'.
          assert (hview (hforget (chans_of (fout Σ' E1)) (ΞA' ∪ ΞB)) !! edual e0 = hview ΞA' !! edual e0) as Ev.
          { rewrite !lookup_hview, hforget_lookup_ifc.
            - rewrite lookup_union. destruct (ΞB !! edual e0) eqn:Eb.
              + exfalso. apply (B_notA (edual e0)); [by eapply elem_of_dom_2|by rewrite ech_edual].
              + by destruct (ΞA' !! edual e0).
            - rewrite ech_edual, EK'. intros Z. apply (K_notA e0); [clear -Z; set_solver|done]. }
          apply Tp. rewrite lookup_union in E0' |- *. by rewrite <-Ev.
        * exfalso. by apply (NB e0 F0).
        * destruct (HKe e0 Hq F0) as [ena Ea].
          destruct (Hso e0 ena Ea F0) as (S7 & a7 & E7 & H7 & _). rewrite E0 in E7. injection E7 as ->. simpl.
          rewrite H7 by (by apply K_notA). destruct (decide (idle ena.1.1)) as [Hid|Hl]; [by left|]. exfalso.
          apply D0. apply elem_of_dom. rewrite lookup_hforget, (lookup_union_Some_l _ _ _ _ Ea). simpl.
          rewrite decide_True, decide_False by done. by eexists.
    - exact AV.
    - pose proof (sscope_set _ (<[i := e']> qc.2) _ _ HΘ) as Es. change (qA.1 ∪ qB.1 ∪ K) with qc.1 in Es.
      cbn [snd]. rewrite Es, Eq'. exact (Comp _ _ _ _ _ _ _ AP Hc').
  Qed.

  (** Q-Recv of the composite. *)
  Lemma off_recv i o w q' : istep qc (EvOffer i (SRecv o w)) q' → i ∈ dom qA.2 →
    mq_recv κ cm n (Vm κ cm) (Pm κ cm) W1 (hforget K (ΞA ∪ ΞB)) T qc i o w q'.
  Proof.
    intros Hst HiA. destruct (off_inv _ _ _ _ Hst) as (e & e' & Hi & He & Hsub & ->).
    apply side_A in Hi; [|done]. pose proof (sub_off _ _ _ _ Hi He Hsub) as HstA.
    assert (ech o ∉ qc.1) as Ho by (simpl in Hsub; clear -Hsub; set_solver).
    pose proof HA as (_ & _ & _ & (_ & _ & RA & _)).
    destruct (RA i o w _ HstA) as (S0 & x & fm & m & U & S & Lo & Uo & Hpay & AR).
    destruct (not_K _ _ _ Lo Ho) as [LoA Do].
    pose proof (cls_1 _ _ _ _ _ _ Hc o Do) as (B1 & B2 & B3 & B4 & B5 & _).
    exists S0, x, fm, m, U, S. split_and!; [by apply hifc_lk|done| |].
    { apply cnt_intro. intros N Hcm. destruct (cnt_elim _ _ _ Hcm Hpay) as [Ξa Hl].
      exists (hforget K (Ξa ∪ ΞB)). apply hlow_hforget, hlow_frame; [done|]. intros o' he E Eh. apply (othB N i Hcm HiA o' he E). rewrite Eh. clear. set_solver. }
    intros j Ψin Ξ' Kr Hj Hdj [-> Hok] Hif' Hcnt HV.
    set (vS := (S, x⁺)) in *.
    rewrite Ecf in Hok, Hif', Hcnt |- *. rewrite insert_union_l in Hok, Hif', Hcnt |- *.
    pose proof (conn_retype1 _ _ _ _ _ _ o vS Hc Do) as Hc1.
    set (Θ2 := mproj Ψin) in *.
    assert (set_map ech (dom Θ2) ## qA.1 ∪ qB.1 ∪ K) as HΘ by (unfold Θ2; rewrite dom_mproj; exact Hdj).
    pose proof (rcv_ok1 _ ΣCA ΣB ΣDB qA.1 qB.1 Hc1 Θ2 HΘ Hok) as Hok1.
    pose proof (rcv_conn _ ΣCA ΣB ΣDB qA.1 qB.1 Hc1 Θ2 HΘ Hok) as Hcn.
    pose proof (rcv_iface _ ΣCA ΣB ΣDB qA.1 qB.1 Hc1 Θ2 HΘ Hok) as Hifc.
    pose proof (rcv_chans _ ΣCA ΣB ΣDB qA.1 qB.1 Hc1 Θ2 HΘ Hok) as Hch.
    set (E1 := recv_env (<[o := vS]> ΣA ∪ ΣCA) Θ2) in *.
    set (Σ' := recv_env (<[o := vS]> ΣA ∪ ΣB) Θ2) in *.
    set (RB1 := ifc_closed (<[o := vS]> ΣA ∪ ΣCA) Θ2).
    assert (<[o := vS]> (mproj (hifc qA.1 ΞA)) = <[o := vS]> ΣA ∪ ΣCA) as EA' by (by rewrite EA, insert_union_l).
    assert (set_map ech (dom Ψin) ## qA.1) as HdjA by (clear -Hdj; simpl in Hdj; set_solver).
    (* Ψin is fresh for the composite *)
    assert (∀ k, k ∈ dom Ψin → k ∉ dom ΞA ∧ k ∉ dom ΞB) as Fr.
    { intros k Hk. assert (ech k ∉ qc.1) as Hk1 by (intros C; apply (Hdj (ech k)); [by apply elem_of_map_2|done]).
      assert (k ∉ dom (<[o := vS]> ΣA ∪ ΣB)) as Hk2 by (apply Hok; unfold Θ2; by rewrite dom_mproj).
      rewrite dom_union_L, dom_insert_L in Hk2. split; intros D.
      - destruct (held_restr_or_ifc qA.1 ΞA k D) as [R|R]; [apply Hk1; simpl; clear -R; set_solver|].
        rewrite EA, dom_union_L in R. apply elem_of_union in R as [R|R]; [clear -R Hk2; set_solver|].
        apply Hk1. simpl. apply elem_of_union_r. by apply elem_of_chans_of.
      - destruct (held_restr_or_ifc qB.1 ΞB k D) as [R|R]; [apply Hk1; simpl; clear -R; set_solver|].
        rewrite EB, dom_union_L in R. apply elem_of_union in R as [R|R]; [clear -R Hk2; set_solver|].
        apply Hk1. simpl. apply elem_of_union_r. rewrite <-(hc_KD _ _ _ _ _ _ _ _ _ Hm). by apply elem_of_chans_of. }
    (* side A's held ends after the receive *)
    assert (∃ ΞA', mproj (hifc (qA.1 ∪ RB1) ΞA') = E1 ∧
       cnt cm (λ _, mwf Ψin ∧ (∀ o' en, Ψin !! o' = Some en → is_Some en.2.2.1) ∧
                    mrecv_ok (<[o := ((S, x⁺), (fm.2.1, fm.2))]> (hview ΞA)) Ψin ∧ hrecv RB1 i o Ψin ΞA ΞA') ∧
       (∀ N, cm = Some N → Ξ' = hforget (chans_of (fout Σ' E1)) (ΞA' ∪ ΞB) ∧ hcut (chans_of (fout Σ' E1)) ΞA' ΞB)) as (ΞA' & HifA & HcntA & HΞ').
    { destruct (cm_cases cm) as [Hcm|[N Hcm]].
      - exists (hlift E1). split; [|split; [by rewrite Hcm|intros N' E; rewrite Hcm in E; discriminate]].
        apply mproj_hifc_hlift. unfold E1, RB1. apply recv_env_chans; [exact Hok1| |].
        + rewrite chans_of_union, chans_of_insert_dom by done. pose proof Hc as [_ _ _ _ _ _ _ _ _ _ HC1 _]. clear -HC1. set_solver.
        + unfold Θ2. rewrite dom_mproj. clear -HdjA. set_solver.
      - destruct (cnt_elim _ _ _ Hcm Hcnt) as (Hw & Hcap & Hmr & Hrv).
        destruct Hrv as (S0' & x' & a & m' & ξ' & U' & S' & Ξq & L & Uf & HL & EΞq & EΞ').
        assert (∀ k, ech k ∉ K → hforget K (ΞA ∪ ΞB) !! k = (ΞA ∪ ΞB) !! k) as LcK by (intros k Hk; by rewrite hforget_lookup_ifc).
        assert (ΞA !! o = Some (i, ((S0', x'), (a, m')))) as LA.
        { rewrite LcK in L by (intros Z; apply Ho; simpl; clear -Z; set_solver).
          apply lookup_union_Some_raw in L as [L|[N0 L]]; [done|]. exfalso.
          unfold hifc in Lo. apply map_lookup_filter_Some in Lo as [Lo0 _]. rewrite lookup_hview, N0 in Lo0. done. }
        assert (hifc qA.1 ΞA !! o = Some ((S0', x'), (a, m'))) as LoA'.
        { unfold hifc. apply map_lookup_filter_Some. split; [by rewrite lookup_hview, LA|]. simpl. intros C. apply Ho. simpl. clear -C. set_solver. }
        rewrite Lo in LoA'. injection LoA' as <- <- Efm. subst fm.
        assert (hpay i {[o]} ΞA) as HpA.
        { destruct (cnt_elim _ _ _ Hcm Hpay) as [Ξa Hl]. exact (hpay_of_hlow _ _ _ _ Hl). }
        set (arr := (λ en : mentry, (i, en)) <$> Ψin).
        set (YA := <[o := (i, ((S', x⁺), (m'.1, m')))]> (hlmax i {[o]} ΞA) ∪ arr).
        set (ΞA' := hforget RB1 YA).
        assert (hrecv RB1 i o Ψin ΞA ΞA') as HrA by (exists S0, x, a, m', ξ', U', S', (hlmax i {[o]} ΞA); split_and!; [done|done|by apply hlmax_hlow|done|done]).
        assert (∀ k, k ∈ dom arr → ech k ∉ qc.1) as Farr.
        { intros k Hk Hc0. unfold arr in Hk. rewrite dom_fmap_L in Hk. apply (Hdj (ech k)); [by apply elem_of_map_2|done]. }
        assert (RB1 ## qA.1 ∪ qB.1 ∪ K) as HRB.
        { pose proof (closed_sub (<[o := vS]> ΣA ∪ ΣCA) Θ2) as Hb. unfold RB1. clear -Hb HΘ. set_solver. }
        assert (ifc_closed (<[o := vS]> ΣA ∪ ΣB) Θ2 ## qA.1 ∪ qB.1 ∪ K) as HKc.
        { pose proof (closed_sub (<[o := vS]> ΣA ∪ ΣB) Θ2) as Hb. clear -Hb HΘ. set_solver. }
        pose proof Hcn as [_ _ _ _ _ _ _ _ _ _ HC1' HC2'].
        assert (chans_of (fout Σ' E1) ## qA.1 ∪ RB1) as HK1 by (clear -HC1'; set_solver).
        assert (chans_of (fout Σ' E1) ## qB.1) as HK2 by (clear -HC2'; set_solver).
        clear HC1' HC2'.
        exists ΞA'. split_and!.
        + unfold E1, RB1. rewrite <-EA'. eapply (hrecv_env RB1 i o Ψin ΞA ΞA' qA.1 S0 x (a, m') m U S);
            [exact LA|exact Uo| |exact HrA| |exact HdjA|change (ifc_matches (<[o := vS]> (mproj (hifc qA.1 ΞA))) Θ2); rewrite EA'; exact Hok1].
          * intros C. apply Ho. simpl. clear -C. set_solver.
          * intros c Hc0. apply elem_of_union_r. unfold RB1 in Hc0. rewrite <-EA' in Hc0. exact Hc0.
        + rewrite Hcm. split_and!; [done|done| |done].
          intros o' en en' E1' E2'. apply (Hmr o' en en' E1').
          assert (ech o' ∉ K) as Ko'.
          { intros Z. apply (Hdj (ech o')); [apply elem_of_map_2; by eapply elem_of_dom_2|simpl; clear -Z; set_solver]. }
          apply lookup_union_Some_raw in E2' as [E2'|[N2 E2']].
          * apply lookup_union_Some_l. destruct (decide (edual o' = o)) as [Eo|Ne]; [rewrite Eo in E2' |- *; by rewrite lookup_insert_eq in E2' |- *|].
            rewrite lookup_insert_ne in E2' |- * by (by apply not_eq_sym). rewrite lookup_hview in E2' |- *.
            rewrite LcK by (by rewrite ech_edual).
            rewrite lookup_union. destruct (ΞA !! edual o') eqn:EA0; [|done]. simpl in E2' |- *.
            destruct (ΞB !! edual o') eqn:EB0; [|done]. exfalso. apply (Hdis (edual o')); by eapply elem_of_dom_2.
          * apply lookup_union_Some_raw. right. split; [|done].
            assert (edual o' ∈ dom Ψin) as Dd by (by eapply elem_of_dom_2).
            destruct (Fr _ Dd) as [NA NB].
            assert (edual o' ≠ o) as Ne by (intros Eo; apply NA; rewrite Eo; by eapply elem_of_dom_2).
            rewrite lookup_insert_ne by (by apply not_eq_sym).
            rewrite lookup_hview, LcK by (by rewrite ech_edual).
            rewrite lookup_union, (not_elem_of_dom_1 _ _ NA), (not_elem_of_dom_1 _ _ NB). done.
        + intros N' E. rewrite Hcm in E. injection E as <-. split.
          * (* the composite's held ends after the receive *)
            assert (hlmax i {[o]} (ΞA ∪ ΞB) = hlmax i {[o]} ΞA ∪ ΞB) as HmU.
            { apply map_eq. intros k. rewrite !lookup_hlmax, !lookup_union, !lookup_hlmax.
              destruct (ΞA !! k) as [he|] eqn:EA0, (ΞB !! k) as [hb|] eqn:EB0; simpl; try done.
              rewrite decide_False; [done|]. intros [Ht _]. apply (othB N i Hcm HiA k hb EB0). rewrite Ht. clear. set_solver. }
            assert (o ∉ dom ΞB) as NoB by (intros Z; apply (Hdis o); [by eapply elem_of_dom_2|done]).
            assert (dom (hlmax i {[o]} ΞA) = dom ΞA) as Dm by exact (hlow_dom _ _ _ _ (hlmax_hlow _ _ _ HpA)).
            assert (ifc_closed (<[o := vS]> ΣA ∪ ΣB) Θ2 ∪ K = chans_of (fout Σ' E1) ∪ RB1) as EKK.
            { pose proof K_disj as HKd. unfold RB1 in *. clear -Hch HRB HKc HK1 HK2 HKd. simpl in Hch.
              remember (ifc_closed (<[o := vS]> ΣA ∪ ΣB) Θ2) as X1 eqn:EX1.
              remember (ifc_closed (<[o := vS]> ΣA ∪ ΣCA) Θ2) as X2 eqn:EX2.
              remember (chans_of (fout Σ' E1)) as X3 eqn:EX3. remember K as X4 eqn:EX4.
              remember qA.1 as A0 eqn:EA0. remember qB.1 as B0 eqn:EB0.
              clear EX1 EX2 EX3 EX4 EA0 EB0. set_solver. }
            assert (∀ k, k ∈ dom arr → ech k ∉ K) as AK by (intros k Hk Z; apply (Farr k Hk); simpl; clear -Z; set_solver).
            assert (dom (<[o := (i, ((S', x⁺), (m'.1, m')))]> (hlmax i {[o]} ΞA ∪ ΞB)) ## dom arr) as D1.
            { unfold arr. rewrite dom_insert_L, dom_union_L, dom_fmap_L, Dm. intros k Hk Hk'. destruct (Fr k Hk') as [NA NB].
              apply elem_of_union in Hk as [Hk|Hk]; [apply elem_of_singleton in Hk as ->; apply NA; by eapply elem_of_dom_2|].
              apply elem_of_union in Hk as [Hk|Hk]; done. }
            assert (dom YA ## dom ΞB) as DYB.
            { unfold YA, arr. rewrite dom_union_L, dom_insert_L, dom_fmap_L, Dm.
              intros k Hk Hk'. apply elem_of_union in Hk as [Hk|Hk]; [apply elem_of_union in Hk as [Hk|Hk]|].
              - apply elem_of_singleton in Hk as ->. by apply NoB.
              - by apply (Hdis k).
              - by destruct (Fr k Hk) as [_ NB]. }
            assert (∀ k, k ∈ dom ΞB → ech k ∉ RB1) as BR.
            { intros k Hk Z. unfold RB1 in Z. apply closed_elem in Z as (o0 & Ho0 & Ek & Hd0).
              unfold Θ2 in Ho0, Hd0. rewrite dom_mproj in Ho0, Hd0.
              destruct (ech_eq o0 k Ek) as [-> | ->].
              - by destruct (Fr o0 Ho0) as [_ NB].
              - destruct Hd0 as [Hd0|Hd0]; [|by destruct (Fr _ Hd0) as [_ NB]].
                rewrite dom_union_L, dom_insert_L in Hd0. apply (Hdis (edual o0)); [|done].
                apply elem_of_union in Hd0 as [Hd0|Hd0]; [apply elem_of_union in Hd0 as [Hd0|Hd0]|].
                + apply elem_of_singleton in Hd0 as ->. by eapply elem_of_dom_2.
                + apply (hc_sub1 _ _ _ _ _ _ _ _ _ Hm). rewrite dom_union_L. by apply elem_of_union_l.
                + apply (hc_sub1 _ _ _ _ _ _ _ _ _ Hm). rewrite dom_union_L. by apply elem_of_union_r. }
            rewrite EΞ', EΞq, <-hlmax_hforget, HmU.
            rewrite <-(hforget_insert K _ o) by (intros Z; apply Ho; simpl; clear -Z; set_solver).
            change ((λ en : mentry, (i, en)) <$> Ψin) with arr. rewrite <-(hforget_union_off K _ arr AK D1), hforget_hforget.
            unfold ΞA'. rewrite <-(hforget_union_off RB1 YA ΞB BR DYB), hforget_hforget, <-EKK.
            f_equal. unfold YA. rewrite insert_union_l, <-!(assoc_L (∪)). f_equal.
            apply map_union_comm, map_disjoint_dom. unfold arr. rewrite ?dom_fmap_L. intros k Hk Hk'.
            first [by destruct (Fr k Hk) as [_ NB]|by destruct (Fr k Hk') as [_ NB]].
          * intros o' he he' Ko' F1 F2.
            assert (ech o' ∉ RB1) as NR by (intros Z; apply (HK1 (ech o')); [done|clear -Z; set_solver]).
            unfold ΞA' in F1. rewrite hforget_lookup_ifc in F1 by done.
            destruct (decide (o' ∈ dom Ψin)) as [Din|Din].
            -- destruct (Fr _ Din) as [NA NB].
               assert (o' ≠ o) as Ne by (intros ->; apply NA; by eapply elem_of_dom_2).
               apply elem_of_dom in Din as [en Ein].
               unfold YA, arr in F1. rewrite lookup_arrive_r in F1.
               2:{ rewrite lookup_insert_ne by (by apply not_eq_sym). apply not_elem_of_dom.
                   by rewrite (hlow_dom _ _ _ _ (hlmax_hlow _ _ _ HpA)). }
               rewrite Ein in F1. simpl in F1. injection F1 as <-. simpl.
               apply (Hmr o' en he'.2 Ein). apply lookup_union_Some_l.
               assert (edual o' ≠ o) as Ne'.
               { intros Eo. apply (Hdis o); [|rewrite <-Eo; by eapply elem_of_dom_2]. by eapply elem_of_dom_2. }
               assert (ech o' ∉ K) as Ko''.
               { intros Z. apply (Hdj (ech o')); [apply elem_of_map_2; by eapply elem_of_dom_2|simpl; clear -Z; set_solver]. }
               rewrite lookup_insert_ne by (by apply not_eq_sym). rewrite lookup_hview, LcK by (by rewrite ech_edual).
               rewrite lookup_union, F2.
               destruct (ΞA !! edual o') eqn:EA0; [|done]. exfalso. apply (Hdis (edual o')); by eapply elem_of_dom_2.
            -- unfold YA, arr in F1. rewrite lookup_arrive_l in F1 by (by apply not_elem_of_dom).
               destruct (decide (o' = o)) as [->|Ne].
               ++ exfalso. apply Ho. simpl. apply elem_of_union_r. apply cut_of; [by eapply elem_of_dom_2|by eapply elem_of_dom_2].
               ++ rewrite lookup_insert_ne in F1 by (by apply not_eq_sym).
                  assert (o' ∈ dom ΞA) as DA.
                  { rewrite <-(hlow_dom _ _ _ _ (hlmax_hlow _ _ _ HpA)). by eapply elem_of_dom_2. }
                  assert (ech o' ∈ K) as Ko2 by (apply cut_of; [done|by eapply elem_of_dom_2]).
                  destruct (hshD_hlmax id K i {[o]} ΞA o' he F1 Ko2) as (he0 & E0 & Q1 & Q2).
                  apply (mpairi_shape he0.2 he'.2); [done|done|done|done|].
                  exact (hcutA N Hcm o' he0 he' Ko2 E0 F2). }
    rewrite <-EA' in Hok1.
    assert (RB1 = ifc_closed (<[o := vS]> (mproj (hifc qA.1 ΞA))) Θ2) as HRB by (unfold RB1; by rewrite <-EA').
    pose proof (AR j Ψin ΞA' RB1 Hj HdjA (conj HRB Hok1)) as AR'.
    rewrite EA' in AR'. cbn [fst snd sentc] in AR'. rewrite ?difference_empty_L in AR'. specialize (AR' HifA HcntA HV).
    assert (hconn cm ΞA' (qA.1 ∪ RB1, <[i := e']> qA.2) ΞB qB (fin Σ' E1) (fout Σ' E1) (fin Σ' (ΣB ∪ ΣDB)) (fout Σ' (ΣB ∪ ΣDB))) as Hc'.
    { split_and!.
      - rewrite fin_fout. exact HifA.
      - rewrite fin_fout. exact EB.
      - simpl. apply map_disjoint_dom. rewrite dom_insert_L. pose proof HMd as HMm. apply map_disjoint_dom in HMm.
        apply elem_of_dom_2 in Hi. clear -HMm Hi. set_solver.
      - exact Hcn.
      - apply cnt_intro. intros N Hcm. exact (proj2 (HΞ' N Hcm)). }
    pose proof (CompL j ΞA' (qA.1 ∪ RB1, <[i := e']> qA.2) _ _ _ _ (c_take_lt κ n j Hj) AR' Hc') as HL.
    assert (qconn (qA.1 ∪ RB1, <[i := e']> qA.2) qB (chans_of (fout Σ' E1)) =
      (qc.1 ∪ ifc_closed (<[o := vS]> ΣA ∪ ΣB) Θ2, <[i := e']> qc.2)) as Eq'.
    { unfold qconn. simpl. f_equal; [symmetry; exact Hch|by rewrite insert_union_l]. }
    pose proof (hc_iface_f _ _ _ _ _ _ _ _ _ Hc') as I1. rewrite Hifc in I1.
    pose proof (eq_rect _ (λ q, Pm κ cm j W1 (hforget (chans_of (fout Σ' E1)) (ΞA' ∪ ΞB)) T q) HL _ Eq') as HL'.
    pose proof (eq_rect _ (λ q : config, mproj (hifc q.1 (hforget (chans_of (fout Σ' E1)) (ΞA' ∪ ΞB))) = Σ') I1 _ Eq') as I1'.
    cbn [fst snd sentc] in Hif' |- *. rewrite ?difference_empty_L in Hif' |- *.
    destruct (cm_cases cm) as [Hcm|[N Hcm]].
    - rewrite Hcm in HL' |- *. eapply Pm_none_conv; [|exact HL'].
      apply senv_eqv_of_eq. etransitivity; [exact I1'|]. symmetry. exact Hif'.
    - rewrite (proj1 (HΞ' N Hcm)). exact HL'.
  Qed.
End offers.
