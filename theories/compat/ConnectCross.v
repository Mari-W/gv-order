(** * P-Connect, a message across the cut (on held ends)

    A component sends on a cut end o, the other receives on o‾. The
    sender's offer (Q-Send) gives the payload's entries Ψout, each moved
    end at a lower credit; the receiver's offer (Q-Recv) is read at
    Ψin := Ψout and at the held ends where the receiver takes the
    sender's lowered entries. Its decrement exists by design fix X7. The
    composite's update is the two sides' updates (the decrement of the
    sender, of the receiver, and the move of the payload, [hnext]). *)

From GV Require Export compat.ConnectMsgM.
From GV Require Import compat.Blind compat.HeldForms.

(** The interface after a receive, at any held ends with the protocols,
    points and domain of the receiver's (as [hrecv_env], compat/Fusion.v,
    which reads a decrement). *)
Lemma recv_env_held i o Ψin (Ξ Ξ1 : held) C S x m :
  hfst Ξ1 = hfst Ξ → dom Ξ1 = dom Ξ → o ∈ dom Ξ → ech o ∉ C → set_map ech (dom Ψin) ## C →
  matches (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin) →
  mproj (hifc (C ∪ closed (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin))
    (<[o := (i, ((S, x⁺), (m, m)))]> Ξ1 ∪ ((λ en : mentry, (i, en)) <$> Ψin))) =
    recv_env (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin).
Proof.
  intros Hf1 Hd1 HoΞ No Hdj Hok.
  set (Σ' := <[o := (S, x⁺)]> (mproj (hifc C Ξ))). set (Θ2 := mproj Ψin).
  assert (∀ u, u ∈ dom (mproj (hifc C Ξ)) ↔ ech u ∉ C ∧ u ∈ dom Ξ) as Dh by (intros u; by rewrite dom_mproj, dom_hifc).
  assert (∀ u, u ∈ dom Σ' ↔ u = o ∨ (ech u ∉ C ∧ u ∈ dom Ξ)) as DΣ'.
  { intros u. unfold Σ'. rewrite dom_insert_L, elem_of_union, elem_of_singleton, Dh. done. }
  assert (∀ u, u ∈ dom Θ2 → ech u ∉ C) as NC2.
  { intros u Hu Hc. apply (Hdj (ech u)); [|done]. apply elem_of_map_2. unfold Θ2 in Hu. by rewrite dom_mproj in Hu. }
  assert (∀ u, u ∈ dom Θ2 → u ∉ dom Ξ) as NΞ2.
  { intros u Hu Hu'. apply (proj1 Hok u Hu). apply DΣ'. right. split; [by apply NC2|done]. }
  assert (∀ u, hfst Ξ !! u = None ↔ u ∉ dom Ξ) as HfN.
  { intros u. rewrite lookup_hfst, fmap_None. symmetry. apply not_elem_of_dom. }
  assert (∀ u, hfst (<[o := (i, ((S, x⁺), (m, m)))]> Ξ1 ∪ ((λ en, (i, en)) <$> Ψin)) !! u =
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

Lemma at_cost_lvl κ cm n (X : mprel) (XP : ∀ W Ξ T q, X W Ξ T q → Pm κ cm n W Ξ T q) c W Ξ T' q j :
  mat_cost_P n c (Pm κ cm) X W Ξ T' q → ole (oadd j c) n → Pm κ cm j W Ξ T' q.
Proof.
  intros [A0 A1] Hj. destruct (decide (c = 0)) as [->|Hcz].
  - rewrite oadd_0 in Hj. eapply Pm_down; [exact Hj|by apply XP, A0].
  - by apply A1.
Qed.

Lemma at_cost_V_lvl κ cm n c W Ψ U v j :
  mat_cost_V n c (Vm κ cm) (Vm κ cm n) W Ψ U v → ole (oadd j c) n → Vm κ cm j W Ψ U v.
Proof.
  intros [A0 A1] Hj. destruct (decide (c = 0)) as [->|Hcz].
  - rewrite oadd_0 in Hj. eapply Vm_down; [exact Hj|by apply A0].
  - apply A1; [done|exact (oadd_lt _ _ _ Hcz Hj)|by left].
Qed.

Lemma payload_move κ cm jj W Ψ m U U' x w :
  teq (ty_df U') (ty_df U) → (∀ N, cm = Some N → crT U U') →
  Vm κ cm jj W Ψ (payload_at m U x) w → Vm κ cm jj W Ψ (payload_at m U' x) w.
Proof.
  intros Ht Hc Hv. destruct cm as [N|].
  - exact (Vm_payload_crT κ N m U U' x jj W Ψ w (Hc N eq_refl) Hv).
  - apply Vm_none_rel. apply Vm_none_rel in Hv.
    apply (proj2 (Vrel_teq κ _ _ _ _ _ _ (teq_payload m U U' x Ht))). done.
Qed.

(** The move of a message across the cut: the sender's entries of the
    payload leave its side, the receiver takes them at Ψ. *)
Lemma hmove_arrive i j (A : gset cend) (Ξa Ξb : held) (Ψ : menv) : dom Ψ = A → A ⊆ dom Ξa → dom Ξa ## dom Ξb →
  (∀ e en, Ξa !! e = Some (i, en) → e ∈ A →
     ∃ a', Ψ !! e = Some (en.1, (a', en.2.2)) ∧ (idle en.1.1 ∧ fle a' en.2.2 ∨ flt a' en.2.1)) →
  hmove i j A (Ξa ∪ Ξb) (filter (λ oe : cend * hentry, oe.1 ∉ A) Ξa ∪ (Ξb ∪ ((λ en : mentry, (j, en)) <$> Ψ))).
Proof.
  intros DΨ HA Hd Hmv.
  assert (∀ k, k ∈ A → Ξb !! k = None) as NB.
  { intros k Hk. apply not_elem_of_dom. intros B. apply (Hd k); [by apply HA|done]. }
  assert (∀ k, (filter (λ oe : cend * hentry, oe.1 ∉ A) Ξa ∪ (Ξb ∪ ((λ en : mentry, (j, en)) <$> Ψ))) !! k =
    if decide (k ∈ A) then (λ en : mentry, (j, en)) <$> Ψ !! k else (Ξa ∪ Ξb) !! k) as L.
  { intros k. rewrite !lookup_union, lookup_fmap. destruct (decide (k ∈ A)) as [Hk|Hk].
    - rewrite map_lookup_filter_None_2 by (right; intros ? _; simpl; tauto). rewrite (NB k Hk). by destruct (Ψ !! k).
    - assert (Ψ !! k = None) as -> by (apply not_elem_of_dom; by rewrite DΨ).
      destruct (Ξa !! k) as [he|] eqn:E.
      + rewrite (map_lookup_filter_Some_2 _ _ _ _ E) by done. by destruct (Ξb !! k).
      + rewrite map_lookup_filter_None_2 by (by left). by destruct (Ξb !! k). }
  split_and!.
  - apply set_eq. intros k. rewrite !elem_of_dom, L. destruct (decide (k ∈ A)) as [Hk|Hk]; [|reflexivity].
    rewrite lookup_union. assert (is_Some (Ξa !! k)) as [he E] by (apply elem_of_dom; by apply HA).
    assert (is_Some (Ψ !! k)) as [en E'] by (apply elem_of_dom; by rewrite DΨ).
    rewrite E, E'. simpl. split; intros _; [destruct (Ξb !! k); simpl; eauto|eauto].
  - intros o he E Ho. rewrite L, decide_False by done. done.
  - intros o en Ho E. rewrite L, decide_True by done.
    assert (Ξa !! o = Some (i, en)) as E'.
    { apply lookup_union_Some_raw in E as [E|[E0 E]]; [done|]. exfalso. rewrite (NB o Ho) in E. done. }
    destruct (Hmv o en E' Ho) as (a' & Eo & Ha). exists a'. rewrite Eo. split; done.
Qed.

Lemma uswap (a b c x y z : gset chan) : b ∪ a ∪ c = x ∪ y ∪ z → a ∪ b ∪ c = y ∪ x ∪ z.
Proof. intros H. apply set_eq. intros k. assert (k ∈ b ∪ a ∪ c ↔ k ∈ x ∪ y ∪ z) as Hk by (by rewrite H). set_solver. Qed.

Lemma chans_disj_map (A B : senv) : chans_of A ## chans_of B → A ##ₘ B.
Proof.
  intros H. apply map_disjoint_spec. intros k v1 v2 E1 E2. apply (H (ech k)); apply elem_of_chans_of; by eapply elem_of_dom_2.
Qed.

(** ** The sender's choices at a message across the cut

    The offered send of the sender chooses the protocols of the moved
    restricted ends (Θe, [hsend_out]) and of the staying ones ([hreq]),
    and the staying duals of the moved restricted ends enter its
    interface at Σe. The composite's message takes them over. *)

Lemma hsend_out_frame Cs C i w (Ξ Ξ2 : held) Ψ : Cs ⊆ C → (∀ o he, Ξ2 !! o = Some he → he.1 ≠ i) →
  hsend_out Cs i w Ξ Ψ → hsend_out C i w (Ξ ∪ Ξ2) Ψ.
Proof.
  intros HC H2 [D H]. split; [done|]. intros e en E He.
  apply lookup_union_Some_raw in E as [E|[_ E]]; [|exfalso; by apply (H2 e (i, en) E)].
  destruct (H e en E He) as (S & a' & E' & H1 & H2' & H3). exists S, a'. split_and!; [done| |intros Hn; apply H2'; set_solver|done].
  intros Hc. destruct (decide (ech e ∈ Cs)) as [Hc'|Hc']; [by apply H1|by rewrite (H2' Hc')].
Qed.

(** A moved restricted end is typed by Θe. *)
Lemma send_theta C (Ξ : held) o (Ψv Ψr : menv) (Θe : senv) (Ψout : menv) k en :
  delete o (hifc C Ξ) = Ψv ∪ Ψr → mproj Ψout = mproj Ψv ∪ Θe → ech k ∈ C → Ψout !! k = Some en →
  Θe !! k = Some en.1.
Proof.
  intros Ed HΨ Hk E. assert (mproj Ψout !! k = Some en.1) as M by (apply lookup_mproj_Some; exists en.2; by destruct en).
  rewrite HΨ in M. apply lookup_union_Some_raw in M as [M|[_ M]]; [|done]. exfalso.
  apply lookup_mproj_Some in M as [fm M].
  assert (is_Some ((Ψv ∪ Ψr) !! k)) as [v M'] by (apply lookup_union_is_Some; left; by eexists).
  rewrite <-Ed in M'. apply lookup_delete_Some in M' as [_ M']. apply lookup_hifc_Some in M' as [Nk _]. done.
Qed.

(** A staying end on a channel the send opens is typed by Σe. *)
Lemma send_sigma C C' (Ξ Ξ' : held) o S x (Ψv Ψr : menv) (Σe : senv) k he :
  delete o (hifc C Ξ) = Ψv ∪ Ψr → mproj (hifc C' Ξ') = <[o := (S, x)]> (mproj Ψr ∪ Σe) →
  k ≠ o → ech k ∈ C → ech k ∉ C' → Ξ' !! k = Some he → Σe !! k = Some he.2.1.
Proof.
  intros Ed EΣ Nk Hk Nk' E.
  assert (mproj (hifc C' Ξ') !! k = Some he.2.1) as M.
  { apply lookup_mproj_Some. exists he.2.2. apply lookup_hifc_Some. split; [done|]. exists he.1. by destruct he as [? [[? ?] ?]]. }
  rewrite EΣ, lookup_insert_ne in M by (by apply not_eq_sym). apply lookup_union_Some_raw in M as [M|[_ M]]; [|done]. exfalso.
  apply lookup_mproj_Some in M as [fm M].
  assert (is_Some ((Ψv ∪ Ψr) !! k)) as [v M'] by (apply lookup_union_is_Some; right; by eexists).
  rewrite <-Ed in M'. apply lookup_delete_Some in M' as [_ M']. apply lookup_hifc_Some in M' as [Nk2 _]. done.
Qed.

(** An entry of the sender after its decrement and its choices, against
    its entry before. *)
Lemma send_back i X Cs (Ξs Ξsa Ξsb : held) k he : hlow i X Ξs Ξsa → hreq Cs Ξsa Ξsb → Ξsb !! k = Some he →
  ∃ he0, Ξs !! k = Some he0 ∧ he0.2.1.2 = he.2.1.2 ∧ he0.2.2.2 = he.2.2.2 ∧ (ech k ∉ Cs → he0.2.1.1 = he.2.1.1).
Proof.
  intros HL Hq E. destruct (hreq_lookup_r _ _ _ _ _ Hq E) as (S & Ea & _ & HS).
  destruct (hshD_hlow id {[ech k]} _ _ _ _ HL k _ Ea) as (he0 & E0 & Q1 & Q2); [by apply elem_of_singleton|].
  exists he0. simpl in Q1, Q2. rewrite Q1. split_and!; [done|done|done|]. intros Hc. simpl. by rewrite (HS Hc).
Qed.

(** The composite's message across the cut: the sender's offered send
    (its decrement and its choices) and the receiver's decrement and
    arrivals, as the paper form of [hnext_msg]. *)
Lemma hnext_msg_cut N C Cs i j o w (Ξs Ξr : held) S0 x a m S0' x' a' m' S S' (Ξsa Ξsb Ξra : held) (Ψout : menv) :
  i ≠ j → Cs ⊆ C → dom Ξs ## dom Ξr →
  Ξs !! o = Some (i, ((S0, x), (a, m))) → Ξr !! edual o = Some (j, ((S0', x'), (a', m'))) → (idle S ↔ idle S') →
  (∀ e, e ∈ fends w → holds Ξs i e) → hlow i ({[o]} ∪ fends w) Ξs Ξsa → hreq Cs Ξsa Ξsb →
  hlow j {[edual o]} Ξr Ξra → (∀ o he, Ξr !! o = Some he → he.1 ≠ i) → (∀ o he, Ξs !! o = Some he → he.1 ≠ j) →
  hsend_out Cs i w Ξs Ψout →
  hnext N C (EvSync i j (SSend o w)) (Ξs ∪ Ξr)
    (<[o := (i, ((S, x⁺), (m, m)))]> (filter (λ oe : cend * hentry, oe.1 ∉ fends w) Ξsb) ∪
     (<[edual o := (j, ((S', x'⁺), (m', m')))]> Ξra ∪ ((λ en : mentry, (j, en)) <$> Ψout))).
Proof.
  intros Nij HC Hd Eo Eo' Hid Hw La Rb Lr Hri Hsj Hso.
  assert (dom Ξsa = dom Ξs) as Dsa by exact (hlow_dom _ _ _ _ La).
  assert (dom Ξsb = dom Ξs) as Dsb by (rewrite <-(hreq_dom _ _ _ Rb); exact Dsa).
  assert (dom Ξra = dom Ξr) as Dra by exact (hlow_dom _ _ _ _ Lr).
  assert (edual o ∉ dom Ξs) as No' by (intros A; apply (Hd (edual o)); [done|by eapply elem_of_dom_2]).
  assert (∀ e, e ∈ fends w → e ∉ dom Ξra) as Nw.
  { intros e He A. rewrite Dra in A. apply (Hd e); [exact (holds_dom _ _ _ (Hw e He))|done]. }
  apply hnext_msg; [done|].
  exists S0, x, a, m, S0', x', a', m', S, S', (Ξsa ∪ Ξr), (Ξsa ∪ Ξra), Ψout,
    (filter (λ oe : cend * hentry, oe.1 ∉ fends w) Ξsb ∪ Ξra).
  split_and!.
  - by apply lookup_union_Some_l.
  - by rewrite lookup_union_r_held.
  - done.
  - intros e He. by apply holds_frame, Hw.
  - by apply hlow_frame.
  - apply hlow_frame_l; [done| |by rewrite Dsa]. intros k he E Ht.
    destruct (hlow_holder _ _ _ _ _ _ La E) as (he0 & E0 & Q). apply (Hsj k he0 E0). by rewrite Q.
  - by apply (hsend_out_frame Cs).
  - rewrite filter_frame by (intros k Hk Hkw; by apply (Nw k Hkw)). apply hreq_union_r, (hreq_sub Cs); [done|]. by apply hreq_filter.
  - rewrite <-!insert_union_l. rewrite <-insert_union_r; [by rewrite map_union_assoc|].
    apply map_lookup_filter_None_2. left. apply not_elem_of_dom. by rewrite Dsb.
Qed.

Section cmsg.
  Context (κ : ctable) (cm : option fuel) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel).
  Context (Ξ1 Ξ2 : held) (Σ1 ΣC Σ2 ΣD : senv) (q1 q2 : config).
  Context (CC : cctx κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2).
  Local Abbreviation K := (chans_of ΣC).
  Local Abbreviation qc := (qconn q1 q2 (chans_of ΣC)).

  Local Lemma Hm : hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD.
  Proof. exact (cc_Hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma Hc : conn Σ1 ΣC q1.1 Σ2 ΣD q2.1.
  Proof. exact (cc_Hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma E1 : mproj (hifc q1.1 Ξ1) = Σ1 ∪ ΣC.
  Proof. exact (hc_E1 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma E2 : mproj (hifc q2.1 Ξ2) = Σ2 ∪ ΣD.
  Proof. exact (hc_E2 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma HMd : q1.2 ##ₘ q2.2.
  Proof. exact (hc_M _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma KD : chans_of ΣD = K.
  Proof. exact (hc_KD _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma Hdis : dom Ξ1 ## dom Ξ2.
  Proof. exact (hc_disj _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma ch1 o : o ∈ dom Ξ1 → ech o ∈ q1.1 ∨ ech o ∈ chans_of Σ1 ∨ ech o ∈ K.
  Proof. exact (hc_ch1 _ _ _ _ _ _ _ _ _ Hm o). Qed.
  Local Lemma ch2 o : o ∈ dom Ξ2 → ech o ∈ q2.1 ∨ ech o ∈ chans_of Σ2 ∨ ech o ∈ K.
  Proof. exact (hc_ch2 _ _ _ _ _ _ _ _ _ Hm o). Qed.
  Local Lemma hok1 N : cm = Some N → hok N T q1 Ξ1.
  Proof. intros Hcm. pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hok2 N : cm = Some N → hok N TUnit q2 Ξ2.
  Proof. intros Hcm. pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hcut0 N : cm = Some N → hcut N K Ξ1 Ξ2.
  Proof. intros Hcm. pose proof (hc_cut _ _ _ _ _ _ _ _ _ Hm) as H. by rewrite Hcm in H. Qed.
  Local Lemma thr1 N : cm = Some N → ∀ o he, Ξ1 !! o = Some he → he.1 ∈ dom q1.2.
  Proof. intros Hcm o [t en] E. apply elem_of_dom. exact (hk_thread (hok1 N Hcm) o t en E). Qed.
  Local Lemma thr2 N : cm = Some N → ∀ o he, Ξ2 !! o = Some he → he.1 ∈ dom q2.2.
  Proof. intros Hcm o [t en] E. apply elem_of_dom. exact (hk_thread (hok2 N Hcm) o t en E). Qed.
  Local Lemma nd12 t : t ∈ dom q1.2 → t ∉ dom q2.2.
  Proof. intros A B. pose proof HMd as H. apply map_disjoint_dom in H. by apply (H t). Qed.
  Local Lemma lk1 o sx fm : hifc q1.1 Ξ1 !! o = Some (sx, fm) → (Σ1 ∪ ΣC) !! o = Some sx.
  Proof. intros H. rewrite <-E1. apply lookup_mproj_Some. eauto. Qed.
  Local Lemma lk2 o sx fm : hifc q2.1 Ξ2 !! o = Some (sx, fm) → (Σ2 ∪ ΣD) !! o = Some sx.
  Proof. intros H. rewrite <-E2. apply lookup_mproj_Some. eauto. Qed.
  (** An end of each side on one channel: the channel is cut. *)
  Local Lemma cut_of o : o ∈ dom Ξ1 → edual o ∈ dom Ξ2 → ech o ∈ K.
  Proof.
    intros A B. pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    destruct (ch1 o A) as [Z|[Z|Z]], (ch2 _ B) as [Z'|[Z'|Z']]; rewrite ?ech_edual in Z'; try done; set_solver.
  Qed.

  (** A message across the cut, q1 sending on o and q2 receiving on o‾. *)
  Lemma tau_msg12 i j o w e e' f f' :
    q1.2 !! i = Some e → q2.2 !! j = Some f →
    tstep e (LSess (SSend o w)) e' → tstep f (LSess (SRecv (edual o) w)) f' →
    ∃ Ξ', htau cm (EvSync i j (SSend o w)) qc (qc.1, <[j := f']> (<[i := e']> qc.2)) (Ξ1 ∪ Ξ2) Ξ' ∧
      mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (qc.1, <[j := f']> (<[i := e']> qc.2)).
  Proof.
    intros Hi Hj He Hf.
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & S1s & _)).
    pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & S2r & _)).
    assert (ech o ∉ q1.1 → istep q1 (EvOffer i (SSend o w)) (q1.1 ∖ sentc (SSend o w), <[i := e']> q1.2)) as St1.
    { intros N1. rewrite (surjective_pairing q1) at 1. eapply p_act_session; [exact Hi|exact He|simpl; set_solver]. }
    assert (ech o ∉ q2.1 → istep q2 (EvOffer j (SRecv (edual o) w)) (q2.1 ∖ sentc (SRecv (edual o) w), <[j := f']> q2.2)) as St2.
    { intros N2. rewrite (surjective_pairing q2) at 1. eapply p_act_session; [exact Hj|exact Hf|simpl; rewrite ech_edual; set_solver]. }
    assert (ech o ∉ q1.1) as Hn1.
    { intros Ho. destruct (S2r _ _ _ _ (St2 ltac:(set_solver))) as (S0 & x & fm & m & U & S & Hl & _).
      apply lk2, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, HKD, ech_edual in Hl. set_solver. }
    assert (ech o ∉ q2.1) as Hn2.
    { intros Ho. destruct (S1s _ _ _ _ (St1 Hn1)) as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ' & Hl & _).
      apply lk1, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union in Hl. set_solver. }
    destruct (S1s _ _ _ _ (St1 Hn1)) as (S0 & x & fm & m & U & Sc & Ψv & Ψr & Θe & Σe & Ψout & Ξ1' &
      L1 & U1 & Dvr & Edel & HΘe & Hss & HΨo & EΣ1 & Hcnt & AV & AP).
    destruct (S2r _ _ _ _ (St2 Hn2)) as (S0' & x' & fm' & m' & U' & Sc' & L2 & U2 & HX7 & AR).
    simpl in EΣ1, AP, AR. rewrite difference_empty_L in AR. rewrite E2 in AR.
    pose proof (lk1 _ _ _ L1) as L1s. pose proof (lk2 _ _ _ L2) as L2s.
    assert (ech o ∈ K) as HoK.
    { apply elem_of_dom_2, elem_of_chans_of in L1s as A. apply elem_of_dom_2, elem_of_chans_of in L2s as B.
      rewrite chans_of_union in A, B. rewrite HKD, ech_edual in B. set_solver. }
    assert (o ∉ dom Σ1) as HoΣ1 by (intros A; apply (H1C (ech o)); [by apply elem_of_chans_of|done]).
    assert (edual o ∉ dom Σ2) as HoΣ2.
    { intros A. apply (H2C (ech o)); [rewrite <-ech_edual; by apply elem_of_chans_of|done]. }
    apply lookup_union_Some_raw in L1s as [L1s|[_ Lcs]]; [by apply elem_of_dom_2 in L1s|].
    apply lookup_union_Some_raw in L2s as [L2s|[_ Lds]]; [by apply elem_of_dom_2 in L2s|].
    destruct (proj2 Hcut _ _ _ Lcs) as (S0'' & Ld' & Hdu). rewrite Lds in Ld'. injection Ld' as <- ->.
    destruct (sdual_snd _ _ _ _ _ Hdu U1) as (U'' & S'' & U2' & Hteq & HdS).
    rewrite U2 in U2'. injection U2' as Em EU ES. subst m' U'' S''.
    apply lookup_hifc_Some in L1 as L1h. destruct L1h as [_ [t1 LΞ1]].
    apply lookup_hifc_Some in L2 as L2h. destruct L2h as [_ [t2 LΞ2]].
    assert (∀ N, cm = Some N → crT U U' ∧ ssub (dual Sc) Sc') as Hpd.
    { intros N Ecm. destruct (hcut0 N Ecm o _ _ HoK LΞ1 LΞ2) as [_ Hp]. simpl in Hp.
      destruct (pdual_snd _ _ _ _ _ _ _ _ Hp U1 U2) as (_ & ? & ?). done. }
    rewrite (pt_dual_shift 1 x) in AR.
    set (Σv := mproj Ψv). set (Σr := mproj Ψr).
    assert (Σv ##ₘ Σr) as Dvr' by (by apply mdisj).
    assert (delete o (Σ1 ∪ ΣC) = Σv ∪ Σr) as Edel'.
    { unfold Σv, Σr. rewrite <-mproj_union, <-Edel, mproj_delete, E1. done. }
    rewrite E1 in Hss.
    assert (∀ o', o' ∈ dom Θe → ech o' ∈ q1.1) as HΘe' by (intros o' Ho'; by apply HΘe).
    pose proof (msg_matches Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o S0 x Lcs Σv Σr Θe Σe Dvr' Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hok.
    pose proof (msg_recv_disj Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o S0 x Lcs Σv Σr Θe Σe Dvr' Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hdj.
    pose proof (msg_conn Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o S0 x Lcs Σv Σr Θe Σe Dvr' Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hc'.
    pose proof (msg_iface Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o S0 x Lcs Σv Σr Θe Σe Dvr' Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hif.
    pose proof (msg_chans Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o S0 x Lcs Σv Σr Θe Σe Dvr' Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hch.
    set (E1' := <[o := (Sc, x⁺)]> (Σr ∪ Σe)) in *.
    set (E2' := <[edual o := (Sc', (x⁺)‾)]> (Σ2 ∪ ΣD)) in *.
    set (Σ := Σ1 ∪ Σ2) in *.
    (* the receiver's held ends: its decrement (X7) and the arrivals *)
    assert (∃ Ξ2a, dom Ξ2a = dom Ξ2 ∧ hfst Ξ2a = hfst Ξ2 ∧
        cnt cm (λ _, hlow j {[edual o]} Ξ2 Ξ2a ∧ Ξ2a = hlmax j {[edual o]} Ξ2)) as (Ξ2a & D2a & F2a & L2a0).
    { destruct (cm_cases cm) as [Hcm|[N Hcm]].
      - exists Ξ2. split_and!; [done|done|by rewrite Hcm].
      - rewrite Hcm in HX7. destruct HX7 as [Ξw HLw].
        assert (hlow j {[edual o]} Ξ2 (hlmax j {[edual o]} Ξ2)) as HL by (apply hlmax_hlow; exact (hpay_of_hlow _ _ _ _ HLw)).
        exists (hlmax j {[edual o]} Ξ2).
        split_and!; [exact (hlow_dom _ _ _ _ HL)|exact (hfst_hlow _ _ _ _ HL)|by rewrite Hcm]. }
    assert (cnt cm (λ _, hlow j {[edual o]} Ξ2 Ξ2a)) as L2a.
    { destruct (cm_cases cm) as [Hcm|[N Hcm]]; rewrite Hcm in L2a0 |- *; [done|exact (proj1 L2a0)]. }
    assert (∀ N, cm = Some N → Ξ2a = hlmax j {[edual o]} Ξ2) as E2a.
    { intros N Hcm. rewrite Hcm in L2a0. exact (proj2 L2a0). }
    set (Ξ2' := <[edual o := (j, ((Sc', (x⁺)‾), (fm'.2, fm'.2)))]> Ξ2a ∪ ((λ en : mentry, (j, en)) <$> Ψout)).
    assert (edual o ∈ dom Ξ2) as Hd2o by (by eapply elem_of_dom_2).
    assert (o ∈ dom Ξ1) as Hd1o by (by eapply elem_of_dom_2).
    assert (set_map ech (dom Ψout) ## q2.1) as HdjΨ.
    { rewrite <-dom_mproj, HΨo. exact Hdj. }
    assert (mproj (hifc (q2.1 ∪ closed E2' (mproj Ψout)) Ξ2') = recv_env E2' (mproj Ψout)) as Eenv2.
    { unfold Ξ2', E2'. rewrite <-E2. rewrite <-(pt_dual_shift 1 x).
      apply (recv_env_held j (edual o) Ψout Ξ2 Ξ2a q2.1 Sc' (x‾) fm'.2); [done|done|done|by rewrite ech_edual|done|].
      rewrite E2, HΨo. rewrite (pt_dual_shift 1 x). exact Hok. }
    assert (fends w = dom Ψout) as Hfw.
    { destruct AV as [A0 A1]. destruct (decide (c_give κ = 0)) as [Hz0|Hz0].
      - symmetry. exact (Vm_exact κ cm _ _ _ _ _ (A0 Hz0)).
      - symmetry. exact (Vm_exact κ cm _ _ _ _ _ (A1 Hz0 ozero (cc_Hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) (or_intror eq_refl))). }
    assert (dom Ψout = dom Σv ∪ dom Θe) as DΨo by (rewrite <-dom_mproj, HΨo; apply dom_union_L).
    assert (fchans w = set_map ech (dom Σv ∪ dom Θe)) as Efc by (unfold fchans; by rewrite Hfw, DΨo).
    assert (o ∉ dom Ψout) as NoΨ.
    { rewrite DΨo, elem_of_union. intros [A|A].
      - assert (o ∈ dom (delete o (Σ1 ∪ ΣC))) as B by (rewrite Edel', dom_union_L; set_solver).
        rewrite dom_delete_L in B. set_solver.
      - apply Hn1, HΘe', A. }
    rewrite ?Efc in EΣ1, AP. unfold fchans in EΣ1, AP. rewrite ?Hfw, ?DΨo in EΣ1, AP.
    destruct fm' as [a'' m''].
    set (q1' := (q1.1 ∖ set_map ech (dom Σv ∪ dom Θe), <[i := e']> q1.2)).
    set (q2' := (q2.1 ∪ closed E2' (Σv ∪ Θe), <[j := f']> q2.2)).
    (* the facts at mode [Some N] *)
    assert (∀ N, cm = Some N →
      (mwf Ψout ∧ (∀ o' en, Ψout !! o' = Some en → fle en.2.2 N) ∧
       mrecv_ok N (<[edual o := ((Sc', (x‾)⁺), (m'', m''))]> (hview Ξ2)) Ψout ∧ hrecv j (edual o) Ψout Ξ2 Ξ2') ∧
      hcut N (chans_of (fout Σ E1')) Ξ1' Ξ2' ∧
      hnext N qc.1 (EvSync i j (SSend o w)) (Ξ1 ∪ Ξ2) (Ξ1' ∪ Ξ2')) as SN.
    { intros N Hcm. pose proof (hok1 N Hcm) as Hk1. pose proof (hok2 N Hcm) as Hk2.
      pose proof (cnt_elim _ _ _ Hcm Hcnt) as (Hso & Hnx & Hssd). pose proof (cnt_elim _ _ _ Hcm L2a) as Hlow2. cbn beta in Hlow2.
      destruct Hnx as (S0a & xa & aa & ma & ξa & Ua & Sa & Ξ1a & Ξ1b & Ea & Uea & Hwa & La & Rb & EΞ1').
      rewrite LΞ1 in Ea. injection Ea as Et1 ES0 Ex Efm. subst t1 S0a xa fm.
      rewrite U1 in Uea. injection Uea as Eξ EU' ES'. subst ξa Ua Sa.
      assert (t2 = j) as ->.
      { assert (waits q2 j (edual o)) as Wj by (exists f, (SRecv (edual o) w), f'; split_and!; [done|done|simpl; set_solver]).
        destruct (hk_redex Hk2 j (edual o) Wj) as [en' Ej]. rewrite LΞ2 in Ej. by injection Ej as ->. }
      assert (∀ e en, Ξ1 !! e = Some (i, en) → e ∈ fends w →
        ∃ S a', Ψout !! e = Some ((S, en.1.2), (a', en.2.2)) ∧ (ech e ∈ q1.1 → (idle S ↔ idle en.1.1)) ∧
          (ech e ∉ q1.1 → S = en.1.1) ∧ (idle en.1.1 ∧ fle a' en.2.2 ∨ flt a' en.2.1)) as Hso2 by apply Hso.
      assert (∀ e en', Ψout !! e = Some en' → ∃ en, Ξ1 !! e = Some (i, en) ∧ en'.1.2 = en.1.2 ∧ en'.2.2 = en.2.2 ∧
        (ech e ∉ q1.1 → en'.1.1 = en.1.1)) as LΨ.
      { intros e0 en' E0. assert (e0 ∈ fends w) as He0 by (rewrite Hfw; by eapply elem_of_dom_2).
        destruct (Hwa e0 He0) as [en Ew]. destruct (Hso2 e0 en Ew He0) as (S5 & a0 & Eo & _ & H5 & _). rewrite Eo in E0.
        injection E0 as <-. exists en. split_and!; [done|done|done|exact H5]. }
      assert (∀ k en, ech k ∈ q1.1 → Ψout !! k = Some en → Θe !! k = Some en.1) as Θof.
      { intros k en Hk E. exact (send_theta _ _ _ _ _ _ _ k en Edel HΨo Hk E). }
      assert (∀ k he, k ≠ o → ech k ∈ q1.1 → edual k ∈ dom Θe → Ξ1' !! k = Some he → Σe !! k = Some he.2.1) as Σof.
      { intros k he Nk Hk Hd E. apply (send_sigma q1.1 q1'.1 Ξ1 Ξ1' o Sc (x⁺) Ψv Ψr Σe k he Edel); [exact EΣ1|done|done| |done].
        unfold q1'. simpl. intros [_ A]%elem_of_difference. apply A. apply elem_of_map. exists (edual k).
        split; [by rewrite ech_edual|set_solver]. }
      assert (idle Sc ↔ idle Sc') as Hid.
      { exact (mpair_idle _ _ _ (mpair_msg N S0 x aa ma m U Sc S0' (x‾) a'' m'' m U' Sc' (x⁺) (x‾⁺)
          (hcut0 N Hcm o _ _ HoK LΞ1 LΞ2) U1 U2)). }
      split_and!.
      - intros o' en E. destruct (LΨ o' en E) as (en0 & E0 & Q1 & Q2 & _).
        assert (o' ∈ fends w) as Ho' by (rewrite Hfw; by eapply elem_of_dom_2).
        destruct (Hso2 o' en0 E0 Ho') as (S5 & a0 & Eo & _ & _ & Ha0). rewrite Eo in E. injection E as <-.
        destruct (hk_cap Hk1 o' en0) as (_ & C1 & _); [unfold hview; by rewrite lookup_fmap, E0|]. simpl.
        destruct Ha0 as [[_ ?]|Ha0]; [done|]. eapply fle_trans; [apply flt_fle, Ha0|done].
      - intros o' en E. destruct (LΨ o' en E) as (en0 & E0 & Q1 & Q2 & _). rewrite Q2.
        destruct (hk_cap Hk1 o' en0) as (_ & _ & C2); [unfold hview; by rewrite lookup_fmap, E0|]. done.
      - intros e0 en en' E E'. destruct (LΨ e0 en E) as (ene & Ee & Q1 & Q2 & Q3).
        apply lookup_union_Some_raw in E' as [A|[A0 A]].
        + apply lookup_insert_Some in A as [[Eeo _]|[Ne A]].
          * exfalso. apply edual_inj in Eeo. subst e0. apply NoΨ. by eapply elem_of_dom_2.
          * unfold hview in A. rewrite lookup_fmap in A. apply fmap_Some in A as (h2 & A & ->).
            assert (ech e0 ∈ K) as HK0 by exact (cut_of e0 (elem_of_dom_2 _ _ _ Ee) (elem_of_dom_2 _ _ _ A)).
            assert (ech e0 ∉ q1.1) as Nq by set_solver.
            destruct (hcut0 N Hcm e0 _ _ HK0 Ee A) as [M1 M2].
            split; simpl in *; [by rewrite Q2|by rewrite (Q3 Nq)].
        + destruct (LΨ _ _ A) as (ene' & Ee' & Q1' & Q2' & _).
          assert (ech e0 ∈ q1.1) as Hk1'.
          { apply (hk_both N T q1 Ξ1 e0 Hk1); by eapply elem_of_dom_2. }
          split.
          * rewrite Q2, Q2'. apply (hk_tsum Hk1 e0 ene ene'); [done|unfold hview; by rewrite lookup_fmap, Ee|unfold hview; by rewrite lookup_fmap, Ee'].
          * assert (Θe !! edual e0 = Some en'.1) as T2 by (apply Θof; [by rewrite ech_edual|done]).
            destruct en as [[S5 x5] fm5], en' as [[S6 x6] fm6]. simpl.
            apply (Hssd e0 S5 x5 S6 x6); [exact (Θof e0 _ Hk1' E)|].
            rewrite lookup_union_r; [exact T2|]. apply not_elem_of_dom. intros B.
            destruct Hss as [_ [HΣe _]]. apply HΣe in B as [_ B]. apply B. by eapply elem_of_dom_2.
      - exists S0', (x‾), a'', m'', m, U', Sc', Ξ2a. split_and!; [done|done|done|exact (E2a N Hcm)|].
        unfold Ξ2'. by rewrite (pt_dual_shift 1 x).
      - intros k he he' Hk F1 F2. pose proof F1 as F1'. rewrite EΞ1' in F1.
        destruct (decide (k = o)) as [->|Nk].
        + rewrite lookup_insert_eq in F1. injection F1 as <-. unfold Ξ2' in F2.
          apply lookup_union_Some_raw in F2 as [F2|[F2 _]]; [|by rewrite lookup_insert_eq in F2].
          rewrite lookup_insert_eq in F2. injection F2 as <-. simpl.
          rewrite <-(pt_dual_shift 1 x).
          apply (mpair_msg N S0 x aa ma m U Sc S0' (x‾) a'' m'' m U' Sc'); [|done|done].
          exact (hcut0 N Hcm o _ _ HoK LΞ1 LΞ2).
        + rewrite lookup_insert_ne in F1 by (by apply not_eq_sym). apply map_lookup_filter_Some in F1 as [F1 _].
          destruct (send_back _ _ _ _ _ _ k he La Rb F1) as (he0 & E0 & Q1 & Q2 & Q3).
          unfold Ξ2' in F2. apply lookup_union_Some_raw in F2 as [F2|[N2 F2]].
          * rewrite lookup_insert_ne in F2 by (intros E; apply Nk; by apply edual_inj).
            destruct (hshD_hlow id {[ech (edual k)]} _ _ _ _ Hlow2 (edual k) he' F2) as (he1 & Eh1 & Q1' & Q2'); [by apply elem_of_singleton|].
            assert (ech k ∈ K) as HK0 by exact (cut_of k (elem_of_dom_2 _ _ _ E0) (elem_of_dom_2 _ _ _ Eh1)).
            assert (ech k ∉ q1.1) as Nq by set_solver.
            destruct (hcut0 N Hcm k he0 he1 HK0 E0 Eh1) as [M1 M2].
            split; [rewrite <-Q2, <-Q2'; exact M1|rewrite <-(Q3 Nq), <-Q1'; exact M2].
          * rewrite lookup_fmap in F2. apply fmap_Some in F2 as (en & F2 & ->). simpl.
            destruct (LΨ _ _ F2) as (en1 & Eb & Q1' & Q2' & _).
            assert (ech k ∈ q1.1) as Hk1' by (apply (hk_both N T q1 Ξ1 k Hk1); by eapply elem_of_dom_2).
            assert (edual k ∈ dom Θe) as Hdk.
            { apply elem_of_dom. eexists. apply (Θof (edual k) en); [by rewrite ech_edual|done]. }
            apply mpair_sym. split.
            -- rewrite Q2', <-Q2. apply (hk_tsum Hk1 (edual k) en1 he0.2); [by rewrite ech_edual|unfold hview; by rewrite lookup_fmap, Eb|].
               unfold hview. rewrite edual_edual, lookup_fmap, E0. done.
            -- pose proof (Σof k he Nk Hk1' Hdk F1') as Sk. pose proof (Θof (edual k) en ltac:(by rewrite ech_edual) F2) as Tk.
               destruct en as [[S6 x6] fm6], he as [t5 [[S5 x5] fm5]]. simpl in *.
               apply (Hssd (edual k) S6 x6 S5 x5); [exact Tk|].
               rewrite edual_edual. by apply lookup_union_Some_l.
      - rewrite EΞ1'. unfold Ξ2'.
        apply (hnext_msg_cut N qc.1 q1.1 i j o w Ξ1 Ξ2 S0 x aa ma S0' (x‾) a'' m'' Sc Sc' Ξ1a Ξ1b Ξ2a Ψout).
        + intros ->. apply (nd12 j); by eapply elem_of_dom_2.
        + simpl. set_solver.
        + exact Hdis.
        + done.
        + done.
        + exact Hid.
        + exact Hwa.
        + exact La.
        + exact Rb.
        + exact Hlow2.
        + intros o' he E' Ht. pose proof (thr2 N Hcm o' he E') as A. rewrite Ht in A.
          apply (nd12 i); [by eapply elem_of_dom_2|done].
        + intros o' he E' Ht. pose proof (thr1 N Hcm o' he E') as A. rewrite Ht in A. apply (nd12 j A). by eapply elem_of_dom_2.
        + exact Hso. }
    assert (mproj Ψout = Σv ∪ Θe) as HΨo' by exact HΨo.
    (* the receiver's offer *)
    assert (∀ jj, ole (oadd jj (c_take κ)) n → Pm κ cm jj W1 Ξ2' TUnit q2') as P2.
    { intros jj Hjj. unfold q2'. rewrite <-HΨo'.
      assert (ole (oadd jj (c_give κ)) n) as Hjg.
      { eapply ole_trans; [|exact Hjj]. apply oadd_mono_r. apply c_give_take. }
      apply (AR jj Ψout Ξ2' Hjj HdjΨ).
      - rewrite HΨo'. exact Hok.
      - rewrite HΨo' in Eenv2 |- *. exact Eenv2.
      - apply cnt_intro. intros N Hcm. destruct (SN N Hcm) as [(A1 & A2 & A3 & A4) _]. split_and!; [done|done| |done].
        rewrite (pt_dual_shift 1 x) in A3. exact A3.
      - rewrite payload_at_dual. eapply payload_move; [exact Hteq|intros N Ecm; by destruct (Hpd N Ecm)|].
        eapply at_cost_V_lvl; [exact AV|exact Hjg]. }
    assert (mat_cost_P n (c_take κ) (Pm κ cm) X2 W1 Ξ2' TUnit q2') as A2.
    { split; [intros Hz; pose proof (c_take_pos κ) as Ht; lia|]. intros _ jj Hjj. by apply P2. }
    (* the composite after the message *)
    assert (q1'.2 ##ₘ q2'.2) as HMd'.
    { simpl. assert (q2.2 !! i = None) as Hi2 by (apply not_elem_of_dom, nd12; by eapply elem_of_dom_2).
      assert (q1.2 !! j = None) as Hj1 by (apply not_elem_of_dom; intros A; apply (nd12 j A); by eapply elem_of_dom_2).
      apply map_disjoint_insert_l. split; [by rewrite lookup_insert_ne by (intros ->; congruence)|].
      apply map_disjoint_insert_r. split; [done|exact HMd]. }
    assert (hconn cm Ξ1' q1' Ξ2' q2' (ConnectSplit.fin Σ E1') (fout Σ E1')
      (ConnectSplit.fin Σ (recv_env E2' (Σv ∪ Θe))) (fout Σ (recv_env E2' (Σv ∪ Θe)))) as Hc''.
    { split_and!.
      - unfold q1'. simpl. rewrite EΣ1, fin_fout. done.
      - unfold q2'. simpl. rewrite <-HΨo', Eenv2, HΨo', fin_fout. done.
      - exact HMd'.
      - exact Hc'.
      - apply cnt_intro. intros N Hcm. by destruct (SN N Hcm) as (_ & ? & _). }
    assert ((qc.1, <[j := f']> (<[i := e']> qc.2)) = qconn q1' q2' (chans_of (fout Σ E1'))) as Eqc.
    { unfold qconn, q1', q2'. simpl. rewrite Hch. f_equal.
      assert (q2.2 !! i = None) as Hi2 by (apply not_elem_of_dom, nd12; by eapply elem_of_dom_2).
      assert (q1.2 !! j = None) as Hj1 by (apply not_elem_of_dom; intros A; apply (nd12 j A); by eapply elem_of_dom_2).
      rewrite insert_union_l, insert_union_r by (by rewrite lookup_insert_ne by (intros ->; congruence)). done. }
    rewrite Eqc. exists (Ξ1' ∪ Ξ2'). split.
    - destruct (cm_cases cm) as [Hcm|[N Hcm]].
      + rewrite Hcm. change (mproj (hifc (qconn q1' q2' (chans_of (fout Σ E1'))).1 (Ξ1' ∪ Ξ2')) = mproj (hifc qc.1 (Ξ1 ∪ Ξ2))).
        rewrite (hc_iface _ _ _ _ _ _ _ _ _ Hc''), (hc_iface _ _ _ _ _ _ _ _ _ Hm). exact Hif.
      + rewrite Hcm. simpl. by destruct (SN N Hcm) as (_ & _ & ?).
    - exact (sync_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC (c_give κ) (c_take κ) Ξ1' q1' Ξ2' q2' _ _ _ _ ltac:(lia) ltac:(lia) AP A2 Hc'').
  Qed.

  Local Lemma cut_of2 o : o ∈ dom Ξ2 → edual o ∈ dom Ξ1 → ech o ∈ K.
  Proof. intros A B. rewrite <-ech_edual. apply cut_of; [done|by rewrite edual_edual]. Qed.

  (** A message across the cut, q2 sending on o and q1 receiving on o‾. *)
  Lemma tau_msg21 i j o w e e' f f' :
    q2.2 !! i = Some e → q1.2 !! j = Some f →
    tstep e (LSess (SSend o w)) e' → tstep f (LSess (SRecv (edual o) w)) f' →
    ∃ Ξ', htau cm (EvSync i j (SSend o w)) qc (qc.1, <[j := f']> (<[i := e']> qc.2)) (Ξ1 ∪ Ξ2) Ξ' ∧
      mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (qc.1, <[j := f']> (<[i := e']> qc.2)).
  Proof.
    intros Hi Hj He Hf.
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    pose proof (conn_sym _ _ _ _ _ _ Hc) as Hcs. pose proof Hcs as [_ _ Hcuts _ _ _ _ _ _ _ _ _].
    pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & S2s & _)).
    pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & S1r & _)).
    assert (ech o ∉ q2.1 → istep q2 (EvOffer i (SSend o w)) (q2.1 ∖ sentc (SSend o w), <[i := e']> q2.2)) as St2.
    { intros N2. rewrite (surjective_pairing q2) at 1. eapply p_act_session; [exact Hi|exact He|simpl; set_solver]. }
    assert (ech o ∉ q1.1 → istep q1 (EvOffer j (SRecv (edual o) w)) (q1.1 ∖ sentc (SRecv (edual o) w), <[j := f']> q1.2)) as St1.
    { intros N1. rewrite (surjective_pairing q1) at 1. eapply p_act_session; [exact Hj|exact Hf|simpl; rewrite ech_edual; set_solver]. }
    assert (ech o ∉ q2.1) as Hn2.
    { intros Ho. destruct (S1r _ _ _ _ (St1 ltac:(set_solver))) as (S0 & x & fm & m & U & S & Hl & _).
      apply lk1, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, ech_edual in Hl. set_solver. }
    assert (ech o ∉ q1.1) as Hn1.
    { intros Ho. destruct (S2s _ _ _ _ (St2 Hn2)) as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ' & Hl & _).
      apply lk2, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, HKD in Hl. set_solver. }
    destruct (S2s _ _ _ _ (St2 Hn2)) as (S0 & x & fm & m & U & Sc & Ψv & Ψr & Θe & Σe & Ψout & Ξ2' &
      L2 & U1 & Dvr & Edel & HΘe & Hss & HΨo & EΣ2 & Hcnt & AV & AP).
    destruct (S1r _ _ _ _ (St1 Hn1)) as (S0' & x' & fm' & m' & U' & Sc' & L1 & U2 & HX7 & AR).
    simpl in EΣ2, AP, AR. rewrite difference_empty_L in AR. rewrite E1 in AR.
    pose proof (lk2 _ _ _ L2) as L2s. pose proof (lk1 _ _ _ L1) as L1s.
    assert (ech o ∈ K) as HoK.
    { apply elem_of_dom_2, elem_of_chans_of in L2s as A. apply elem_of_dom_2, elem_of_chans_of in L1s as B.
      rewrite chans_of_union in A, B. rewrite HKD in A. rewrite ech_edual in B. set_solver. }
    assert (o ∉ dom Σ2) as HoΣ2 by (intros A; apply (H2C (ech o)); [by apply elem_of_chans_of|done]).
    assert (edual o ∉ dom Σ1) as HoΣ1.
    { intros A. apply (H1C (ech o)); [rewrite <-ech_edual; by apply elem_of_chans_of|done]. }
    apply lookup_union_Some_raw in L2s as [L2s|[_ Lds]]; [by apply elem_of_dom_2 in L2s|].
    apply lookup_union_Some_raw in L1s as [L1s|[_ Lcs]]; [by apply elem_of_dom_2 in L1s|].
    destruct (proj2 Hcuts _ _ _ Lds) as (S0'' & Lc' & Hdu). rewrite Lcs in Lc'. injection Lc' as <- ->.
    destruct (sdual_snd _ _ _ _ _ Hdu U1) as (U'' & S'' & U2' & Hteq & HdS).
    rewrite U2 in U2'. injection U2' as Em EU ES. subst m' U'' S''.
    apply lookup_hifc_Some in L2 as L2h. destruct L2h as [_ [t2 LΞ2]].
    apply lookup_hifc_Some in L1 as L1h. destruct L1h as [_ [t1 LΞ1]].
    assert (∀ N, cm = Some N → crT U U' ∧ ssub (dual Sc) Sc') as Hpd.
    { intros N Ecm. pose proof (hcut_sym _ _ _ _ (hcut0 N Ecm)) as Hc21.
      destruct (Hc21 o _ _ HoK LΞ2 LΞ1) as [_ Hp]. simpl in Hp.
      destruct (pdual_snd _ _ _ _ _ _ _ _ Hp U1 U2) as (_ & ? & ?). done. }
    rewrite (pt_dual_shift 1 x) in AR.
    set (Σv := mproj Ψv). set (Σr := mproj Ψr).
    assert (Σv ##ₘ Σr) as Dvr' by (by apply mdisj).
    assert (delete o (Σ2 ∪ ΣD) = Σv ∪ Σr) as Edel'.
    { unfold Σv, Σr. rewrite <-mproj_union, <-Edel, mproj_delete, E2. done. }
    rewrite E2 in Hss.
    assert (∀ o', o' ∈ dom Θe → ech o' ∈ q2.1) as HΘe' by (intros o' Ho'; by apply HΘe).
    pose proof (msg_matches Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o S0 x Lds Σv Σr Θe Σe Dvr' Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hok.
    pose proof (msg_recv_disj Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o S0 x Lds Σv Σr Θe Σe Dvr' Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hdj.
    pose proof (msg_conn Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o S0 x Lds Σv Σr Θe Σe Dvr' Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hc'.
    pose proof (msg_iface Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o S0 x Lds Σv Σr Θe Σe Dvr' Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hif.
    pose proof (msg_chans Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o S0 x Lds Σv Σr Θe Σe Dvr' Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hch.
    set (E1' := <[o := (Sc, x⁺)]> (Σr ∪ Σe)) in *.
    set (E2' := <[edual o := (Sc', (x⁺)‾)]> (Σ1 ∪ ΣC)) in *.
    set (Σ := Σ2 ∪ Σ1) in *.
    assert (∃ Ξ1a, dom Ξ1a = dom Ξ1 ∧ hfst Ξ1a = hfst Ξ1 ∧
        cnt cm (λ _, hlow j {[edual o]} Ξ1 Ξ1a ∧ Ξ1a = hlmax j {[edual o]} Ξ1)) as (Ξ1a & D1a & F1a & L1a0).
    { destruct (cm_cases cm) as [Hcm|[N Hcm]].
      - exists Ξ1. split_and!; [done|done|by rewrite Hcm].
      - rewrite Hcm in HX7. destruct HX7 as [Ξw HLw].
        assert (hlow j {[edual o]} Ξ1 (hlmax j {[edual o]} Ξ1)) as HL by (apply hlmax_hlow; exact (hpay_of_hlow _ _ _ _ HLw)).
        exists (hlmax j {[edual o]} Ξ1).
        split_and!; [exact (hlow_dom _ _ _ _ HL)|exact (hfst_hlow _ _ _ _ HL)|by rewrite Hcm]. }
    assert (cnt cm (λ _, hlow j {[edual o]} Ξ1 Ξ1a)) as L1a.
    { destruct (cm_cases cm) as [Hcm|[N Hcm]]; rewrite Hcm in L1a0 |- *; [done|exact (proj1 L1a0)]. }
    assert (∀ N, cm = Some N → Ξ1a = hlmax j {[edual o]} Ξ1) as E1a.
    { intros N Hcm. rewrite Hcm in L1a0. exact (proj2 L1a0). }
    set (Ξ1' := <[edual o := (j, ((Sc', (x⁺)‾), (fm'.2, fm'.2)))]> Ξ1a ∪ ((λ en : mentry, (j, en)) <$> Ψout)).
    assert (edual o ∈ dom Ξ1) as Hd1o by (by eapply elem_of_dom_2).
    assert (o ∈ dom Ξ2) as Hd2o by (by eapply elem_of_dom_2).
    assert (set_map ech (dom Ψout) ## q1.1) as HdjΨ.
    { rewrite <-dom_mproj, HΨo. exact Hdj. }
    assert (mproj (hifc (q1.1 ∪ closed E2' (mproj Ψout)) Ξ1') = recv_env E2' (mproj Ψout)) as Eenv1.
    { unfold Ξ1', E2'. rewrite <-E1. rewrite <-(pt_dual_shift 1 x).
      apply (recv_env_held j (edual o) Ψout Ξ1 Ξ1a q1.1 Sc' (x‾) fm'.2); [done|done|done|by rewrite ech_edual|done|].
      rewrite E1, HΨo. rewrite (pt_dual_shift 1 x). exact Hok. }
    assert (fends w = dom Ψout) as Hfw.
    { destruct AV as [A0 A1]. destruct (decide (c_give κ = 0)) as [Hz0|Hz0].
      - symmetry. exact (Vm_exact κ cm _ _ _ _ _ (A0 Hz0)).
      - symmetry. exact (Vm_exact κ cm _ _ _ _ _ (A1 Hz0 ozero (cc_Hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) (or_intror eq_refl))). }
    assert (dom Ψout = dom Σv ∪ dom Θe) as DΨo by (rewrite <-dom_mproj, HΨo; apply dom_union_L).
    assert (fchans w = set_map ech (dom Σv ∪ dom Θe)) as Efc by (unfold fchans; by rewrite Hfw, DΨo).
    assert (o ∉ dom Ψout) as NoΨ.
    { rewrite DΨo, elem_of_union. intros [A|A].
      - assert (o ∈ dom (delete o (Σ2 ∪ ΣD))) as B by (rewrite Edel', dom_union_L; set_solver).
        rewrite dom_delete_L in B. set_solver.
      - apply Hn2, HΘe', A. }
    rewrite ?Efc in EΣ2, AP. unfold fchans in EΣ2, AP. rewrite ?Hfw, ?DΨo in EΣ2, AP.
    destruct fm' as [a'' m''].
    set (q2' := (q2.1 ∖ set_map ech (dom Σv ∪ dom Θe), <[i := e']> q2.2)).
    set (q1' := (q1.1 ∪ closed E2' (Σv ∪ Θe), <[j := f']> q1.2)).
    assert (∀ N, cm = Some N →
      (mwf Ψout ∧ (∀ o' en, Ψout !! o' = Some en → fle en.2.2 N) ∧
       mrecv_ok N (<[edual o := ((Sc', (x‾)⁺), (m'', m''))]> (hview Ξ1)) Ψout ∧ hrecv j (edual o) Ψout Ξ1 Ξ1') ∧
      hcut N (chans_of (fout Σ E1')) Ξ2' Ξ1' ∧
      hnext N qc.1 (EvSync i j (SSend o w)) (Ξ2 ∪ Ξ1) (Ξ2' ∪ Ξ1')) as SN.
    { intros N Hcm. pose proof (hok1 N Hcm) as Hk1. pose proof (hok2 N Hcm) as Hk2.
      pose proof (hcut_sym _ _ _ _ (hcut0 N Hcm)) as Hc21.
      pose proof (cnt_elim _ _ _ Hcm Hcnt) as (Hso & Hnx & Hssd). pose proof (cnt_elim _ _ _ Hcm L1a) as Hlow1. cbn beta in Hlow1.
      destruct Hnx as (S0a & xa & aa & ma & ξa & Ua & Sa & Ξ2a & Ξ2b & Ea & Uea & Hwa & La & Rb & EΞ2').
      rewrite LΞ2 in Ea. injection Ea as Et2 ES0 Ex Efm. subst t2 S0a xa fm.
      rewrite U1 in Uea. injection Uea as Eξ EU' ES'. subst ξa Ua Sa.
      assert (t1 = j) as ->.
      { assert (waits q1 j (edual o)) as Wj by (exists f, (SRecv (edual o) w), f'; split_and!; [done|done|simpl; set_solver]).
        destruct (hk_redex Hk1 j (edual o) Wj) as [en' Ej]. rewrite LΞ1 in Ej. by injection Ej as ->. }
      assert (∀ e en, Ξ2 !! e = Some (i, en) → e ∈ fends w →
        ∃ S a', Ψout !! e = Some ((S, en.1.2), (a', en.2.2)) ∧ (ech e ∈ q2.1 → (idle S ↔ idle en.1.1)) ∧
          (ech e ∉ q2.1 → S = en.1.1) ∧ (idle en.1.1 ∧ fle a' en.2.2 ∨ flt a' en.2.1)) as Hso2 by apply Hso.
      assert (∀ e en', Ψout !! e = Some en' → ∃ en, Ξ2 !! e = Some (i, en) ∧ en'.1.2 = en.1.2 ∧ en'.2.2 = en.2.2 ∧
        (ech e ∉ q2.1 → en'.1.1 = en.1.1)) as LΨ.
      { intros e0 en' E0. assert (e0 ∈ fends w) as He0 by (rewrite Hfw; by eapply elem_of_dom_2).
        destruct (Hwa e0 He0) as [en Ew]. destruct (Hso2 e0 en Ew He0) as (S5 & a0 & Eo & _ & H5 & _). rewrite Eo in E0.
        injection E0 as <-. exists en. split_and!; [done|done|done|exact H5]. }
      assert (∀ k en, ech k ∈ q2.1 → Ψout !! k = Some en → Θe !! k = Some en.1) as Θof.
      { intros k en Hk E. exact (send_theta _ _ _ _ _ _ _ k en Edel HΨo Hk E). }
      assert (∀ k he, k ≠ o → ech k ∈ q2.1 → edual k ∈ dom Θe → Ξ2' !! k = Some he → Σe !! k = Some he.2.1) as Σof.
      { intros k he Nk Hk Hd E. apply (send_sigma q2.1 q2'.1 Ξ2 Ξ2' o Sc (x⁺) Ψv Ψr Σe k he Edel); [exact EΣ2|done|done| |done].
        unfold q2'. simpl. intros [_ A]%elem_of_difference. apply A. apply elem_of_map. exists (edual k).
        split; [by rewrite ech_edual|set_solver]. }
      assert (idle Sc ↔ idle Sc') as Hid.
      { exact (mpair_idle _ _ _ (mpair_msg N S0 x aa ma m U Sc S0' (x‾) a'' m'' m U' Sc' (x⁺) (x‾⁺)
          (Hc21 o _ _ HoK LΞ2 LΞ1) U1 U2)). }
      split_and!.
      - intros o' en E. destruct (LΨ o' en E) as (en0 & E0 & Q1 & Q2 & _).
        assert (o' ∈ fends w) as Ho' by (rewrite Hfw; by eapply elem_of_dom_2).
        destruct (Hso2 o' en0 E0 Ho') as (S5 & a0 & Eo & _ & _ & Ha0). rewrite Eo in E. injection E as <-.
        destruct (hk_cap Hk2 o' en0) as (_ & C1 & _); [unfold hview; by rewrite lookup_fmap, E0|]. simpl.
        destruct Ha0 as [[_ ?]|Ha0]; [done|]. eapply fle_trans; [apply flt_fle, Ha0|done].
      - intros o' en E. destruct (LΨ o' en E) as (en0 & E0 & Q1 & Q2 & _). rewrite Q2.
        destruct (hk_cap Hk2 o' en0) as (_ & _ & C2); [unfold hview; by rewrite lookup_fmap, E0|]. done.
      - intros e0 en en' E E'. destruct (LΨ e0 en E) as (ene & Ee & Q1 & Q2 & Q3).
        apply lookup_union_Some_raw in E' as [A|[A0 A]].
        + apply lookup_insert_Some in A as [[Eeo _]|[Ne A]].
          * exfalso. apply edual_inj in Eeo. subst e0. apply NoΨ. by eapply elem_of_dom_2.
          * unfold hview in A. rewrite lookup_fmap in A. apply fmap_Some in A as (h2 & A & ->).
            assert (ech e0 ∈ K) as HK0 by exact (cut_of2 e0 (elem_of_dom_2 _ _ _ Ee) (elem_of_dom_2 _ _ _ A)).
            assert (ech e0 ∉ q2.1) as Nq by (pose proof HK0 as HK0'; rewrite <-HKD in HK0'; set_solver).
            destruct (Hc21 e0 _ _ HK0 Ee A) as [M1 M2].
            split; simpl in *; [by rewrite Q2|by rewrite (Q3 Nq)].
        + destruct (LΨ _ _ A) as (ene' & Ee' & Q1' & Q2' & _).
          assert (ech e0 ∈ q2.1) as Hk2'.
          { apply (hk_both N TUnit q2 Ξ2 e0 Hk2); by eapply elem_of_dom_2. }
          split.
          * rewrite Q2, Q2'. apply (hk_tsum Hk2 e0 ene ene'); [done|unfold hview; by rewrite lookup_fmap, Ee|unfold hview; by rewrite lookup_fmap, Ee'].
          * assert (Θe !! edual e0 = Some en'.1) as T2 by (apply Θof; [by rewrite ech_edual|done]).
            destruct en as [[S5 x5] fm5], en' as [[S6 x6] fm6]. simpl.
            apply (Hssd e0 S5 x5 S6 x6); [exact (Θof e0 _ Hk2' E)|].
            rewrite lookup_union_r; [exact T2|]. apply not_elem_of_dom. intros B.
            destruct Hss as [_ [HΣe _]]. apply HΣe in B as [_ B]. apply B. by eapply elem_of_dom_2.
      - exists S0', (x‾), a'', m'', m, U', Sc', Ξ1a. split_and!; [done|done|done|exact (E1a N Hcm)|].
        unfold Ξ1'. by rewrite (pt_dual_shift 1 x).
      - intros k he he' Hk F1 F2. pose proof F1 as F1'. rewrite EΞ2' in F1.
        destruct (decide (k = o)) as [->|Nk].
        + rewrite lookup_insert_eq in F1. injection F1 as <-. unfold Ξ1' in F2.
          apply lookup_union_Some_raw in F2 as [F2|[F2 _]]; [|by rewrite lookup_insert_eq in F2].
          rewrite lookup_insert_eq in F2. injection F2 as <-. simpl.
          rewrite <-(pt_dual_shift 1 x).
          apply (mpair_msg N S0 x aa ma m U Sc S0' (x‾) a'' m'' m U' Sc'); [|done|done].
          exact (Hc21 o _ _ HoK LΞ2 LΞ1).
        + rewrite lookup_insert_ne in F1 by (by apply not_eq_sym). apply map_lookup_filter_Some in F1 as [F1 _].
          destruct (send_back _ _ _ _ _ _ k he La Rb F1) as (he0 & E0 & Q1 & Q2 & Q3).
          unfold Ξ1' in F2. apply lookup_union_Some_raw in F2 as [F2|[N2 F2]].
          * rewrite lookup_insert_ne in F2 by (intros E; apply Nk; by apply edual_inj).
            destruct (hshD_hlow id {[ech (edual k)]} _ _ _ _ Hlow1 (edual k) he' F2) as (he1 & Eh1 & Q1' & Q2'); [by apply elem_of_singleton|].
            assert (ech k ∈ K) as HK0 by exact (cut_of2 k (elem_of_dom_2 _ _ _ E0) (elem_of_dom_2 _ _ _ Eh1)).
            assert (ech k ∉ q2.1) as Nq by (pose proof HK0 as HK0'; rewrite <-HKD in HK0'; set_solver).
            destruct (Hc21 k he0 he1 HK0 E0 Eh1) as [M1 M2].
            split; [rewrite <-Q2, <-Q2'; exact M1|rewrite <-(Q3 Nq), <-Q1'; exact M2].
          * rewrite lookup_fmap in F2. apply fmap_Some in F2 as (en & F2 & ->). simpl.
            destruct (LΨ _ _ F2) as (en1 & Eb & Q1' & Q2' & _).
            assert (ech k ∈ q2.1) as Hk2' by (apply (hk_both N TUnit q2 Ξ2 k Hk2); by eapply elem_of_dom_2).
            assert (edual k ∈ dom Θe) as Hdk.
            { apply elem_of_dom. eexists. apply (Θof (edual k) en); [by rewrite ech_edual|done]. }
            apply mpair_sym. split.
            -- rewrite Q2', <-Q2. apply (hk_tsum Hk2 (edual k) en1 he0.2); [by rewrite ech_edual|unfold hview; by rewrite lookup_fmap, Eb|].
               unfold hview. rewrite edual_edual, lookup_fmap, E0. done.
            -- pose proof (Σof k he Nk Hk2' Hdk F1') as Sk. pose proof (Θof (edual k) en ltac:(by rewrite ech_edual) F2) as Tk.
               destruct en as [[S6 x6] fm6], he as [t5 [[S5 x5] fm5]]. simpl in *.
               apply (Hssd (edual k) S6 x6 S5 x5); [exact Tk|].
               rewrite edual_edual. by apply lookup_union_Some_l.
      - rewrite EΞ2'. unfold Ξ1'.
        apply (hnext_msg_cut N qc.1 q2.1 i j o w Ξ2 Ξ1 S0 x aa ma S0' (x‾) a'' m'' Sc Sc' Ξ2a Ξ2b Ξ1a Ψout).
        + intros ->. apply (nd12 j); by eapply elem_of_dom_2.
        + simpl. set_solver.
        + symmetry. exact Hdis.
        + done.
        + done.
        + exact Hid.
        + exact Hwa.
        + exact La.
        + exact Rb.
        + exact Hlow1.
        + intros o' he E' Ht. pose proof (thr1 N Hcm o' he E') as A. rewrite Ht in A.
          apply (nd12 i A). by eapply elem_of_dom_2.
        + intros o' he E' Ht. pose proof (thr2 N Hcm o' he E') as A. rewrite Ht in A.
          apply (nd12 j); [by eapply elem_of_dom_2|done].
        + exact Hso. }
    assert (mproj Ψout = Σv ∪ Θe) as HΨo' by exact HΨo.
    (* the receiver's offer *)
    assert (∀ jj, ole (oadd jj (c_take κ)) n → Pm κ cm jj W1 Ξ1' T q1') as P1.
    { intros jj Hjj. unfold q1'. rewrite <-HΨo'.
      assert (ole (oadd jj (c_give κ)) n) as Hjg.
      { eapply ole_trans; [|exact Hjj]. apply oadd_mono_r. apply c_give_take. }
      apply (AR jj Ψout Ξ1' Hjj HdjΨ).
      - rewrite HΨo'. exact Hok.
      - rewrite HΨo' in Eenv1 |- *. exact Eenv1.
      - apply cnt_intro. intros N Hcm. destruct (SN N Hcm) as [(A1 & A2 & A3 & A4) _]. split_and!; [done|done| |done].
        rewrite (pt_dual_shift 1 x) in A3. exact A3.
      - rewrite payload_at_dual. eapply payload_move; [exact Hteq|intros N Ecm; by destruct (Hpd N Ecm)|].
        eapply at_cost_V_lvl; [exact AV|exact Hjg]. }
    assert (mat_cost_P n (c_take κ) (Pm κ cm) X1 W1 Ξ1' T q1') as A1.
    { split; [intros Hz; pose proof (c_take_pos κ) as Ht; lia|]. intros _ jj Hjj. by apply P1. }
    assert (q1'.2 ##ₘ q2'.2) as HMd'.
    { simpl. assert (q1.2 !! i = None) as Hi1 by (apply not_elem_of_dom; intros A; apply (nd12 i A); by eapply elem_of_dom_2).
      assert (q2.2 !! j = None) as Hj2 by (apply not_elem_of_dom, nd12; by eapply elem_of_dom_2).
      apply map_disjoint_insert_l. split; [by rewrite lookup_insert_ne by (intros ->; congruence)|].
      apply map_disjoint_insert_r. split; [done|exact HMd]. }
    assert (chans_of (fout Σ (recv_env E2' (Σv ∪ Θe))) = chans_of (fout Σ E1')) as HK'.
    { destruct Hc' as [_ _ Hct _ _ _ _ _ _ _ _ _]. by apply cut_dual_chans. }
    assert (hconn cm Ξ1' q1' Ξ2' q2' (ConnectSplit.fin Σ (recv_env E2' (Σv ∪ Θe))) (fout Σ (recv_env E2' (Σv ∪ Θe)))
      (ConnectSplit.fin Σ E1') (fout Σ E1')) as Hc''.
    { split_and!.
      - unfold q1'. simpl. rewrite <-HΨo', Eenv1, HΨo', fin_fout. done.
      - unfold q2'. simpl. rewrite EΣ2, fin_fout. done.
      - exact HMd'.
      - by apply conn_sym.
      - apply cnt_intro. intros N Hcm. rewrite HK'. apply hcut_sym. by destruct (SN N Hcm) as (_ & ? & _). }
    assert ((qc.1, <[j := f']> (<[i := e']> qc.2)) = qconn q1' q2' (chans_of (fout Σ (recv_env E2' (Σv ∪ Θe))))) as Eqc.
    { unfold qconn, q1', q2'. simpl. rewrite HK'. f_equal.
      - rewrite <-HKD. apply uswap. exact Hch.
      - assert (q1.2 !! i = None) as Hi1 by (apply not_elem_of_dom; intros A; apply (nd12 i A); by eapply elem_of_dom_2).
        assert (q2.2 !! j = None) as Hj2 by (apply not_elem_of_dom, nd12; by eapply elem_of_dom_2).
        rewrite insert_union_r by done. rewrite insert_union_l. done. }
    rewrite Eqc. exists (Ξ1' ∪ Ξ2'). split.
    - destruct (cm_cases cm) as [Hcm|[N Hcm]].
      + rewrite Hcm. change (mproj (hifc (qconn q1' q2' (chans_of (fout Σ (recv_env E2' (Σv ∪ Θe))))).1 (Ξ1' ∪ Ξ2')) = mproj (hifc qc.1 (Ξ1 ∪ Ξ2))).
        rewrite (hc_iface _ _ _ _ _ _ _ _ _ Hc''), (hc_iface _ _ _ _ _ _ _ _ _ Hm).
        destruct Hc' as [_ _ _ _ _ _ D12 _ _ _ _ _].
        rewrite (map_union_comm (ConnectSplit.fin Σ (recv_env E2' (Σv ∪ Θe)))) by (apply chans_disj_map; by symmetry).
        rewrite Hif. unfold Σ. apply map_union_comm, chans_disj_map. by symmetry.
      + rewrite Hcm. simpl. destruct (SN N Hcm) as (_ & _ & Hx).
        rewrite (map_union_comm Ξ1), (map_union_comm Ξ1'); [exact Hx| |].
        * apply map_disjoint_dom. exact (hc_disj _ _ _ _ _ _ _ _ _ Hc'').
        * apply map_disjoint_dom. exact Hdis.
    - exact (sync_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC (c_take κ) (c_give κ) Ξ1' q1' Ξ2' q2' _ _ _ _ ltac:(lia) ltac:(lia) A1 AP Hc'').
  Qed.
End cmsg.
