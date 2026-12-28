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
  ifc_matches (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin) →
  mproj (hifc (C ∪ ifc_closed (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin))
    (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1 ∪ ((λ en : mentry, (i, en)) <$> Ψin))) =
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
     ∃ a', Ψ !! e = Some (en.1, (a', en.2.2)) ∧ (idle en.1.1 ∧ fle a' en.2.2.1 ∨ flt a' en.2.1)) →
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

(** ** The composite's message across the cut

    The composite takes the sender's offered send and the receiver's
    receive as one synchronisation on forgotten held ends: its own update
    moves the held payload ends at the sender's lowered credits ([hmv])
    and acquires again the released channels whose ends the payload
    carries, at the entries the two sides give them ([hacqs]), and its
    ghost step releases the channels whose ends the two sides leave idle
    ([hnext_msg_cut]). *)

Definition hmv (j : nat) (A : gset cend) (Ψ : menv) (Y : held) : held :=
  map_imap (λ (k : cend) (he : hentry), Some (if decide (k ∈ A)
    then (j, (he.2.1, (default he.2.2.1 ((λ en : mentry, en.2.1) <$> Ψ !! k), he.2.2.2))) else he)) Y.

Lemma lookup_hmv j A Ψ Y k : hmv j A Ψ Y !! k = (λ he : hentry, if decide (k ∈ A)
    then (j, (he.2.1, (default he.2.2.1 ((λ en : mentry, en.2.1) <$> Ψ !! k), he.2.2.2))) else he) <$> Y !! k.
Proof. unfold hmv. rewrite map_lookup_imap. by destruct (Y !! k). Qed.

Lemma hmove_hmv i j A Ψ (Y : held) :
  (∀ e en, Y !! e = Some (i, en) → e ∈ A → ∃ a', (λ en : mentry, en.2.1) <$> Ψ !! e = Some a' ∧
     (idle en.1.1 ∧ fle a' en.2.2.1 ∨ flt a' en.2.1)) →
  hmove i j A Y (hmv j A Ψ Y).
Proof.
  intros H. split_and!.
  - apply set_eq. intros k. rewrite !elem_of_dom, lookup_hmv. destruct (Y !! k); simpl; split; intros [? ?]; eauto; done.
  - intros o he E Ho. rewrite lookup_hmv, E. simpl. by rewrite decide_False.
  - intros o en Ho E. destruct (H o en E Ho) as (a' & Ea & Ha). exists a'. rewrite lookup_hmv, E. simpl.
    rewrite decide_True by done. rewrite Ea. simpl. by split.
Qed.

Lemma hforget_sres_ext K D (X : held) : (∀ k he, X !! k = Some he → ech k ∈ D → ech k ∉ K → he.2.1.1 = sres) →
  hforget (K ∪ D) X = hforget K X.
Proof.
  intros H. apply map_eq. intros k. rewrite !lookup_hforget. destruct (X !! k) as [he|] eqn:E; simpl; [|done].
  destruct (decide (ech k ∈ K)) as [A|A]; [by rewrite decide_True by set_solver|].
  destruct (decide (ech k ∈ D)) as [B|B]; [|by rewrite decide_False by set_solver].
  rewrite decide_True by set_solver. pose proof (H k he E B A) as Hs. destruct he as [t [[S0 y] fm]]. simpl in Hs |- *.
  subst S0. by rewrite decide_False by apply sres_live.
Qed.

Lemma fchans_ends w k : ech k ∈ fchans w → k ∈ fends w ∨ edual k ∈ fends w.
Proof. unfold fchans. intros (u & Eu & Hu)%elem_of_map. apply ech_eq in Eu as [<-| ->]; [by left|by right]. Qed.

Lemma fchans_ends' (M : gset cend) k : ech k ∈ mchans M → k ∈ M ∨ edual k ∈ M.
Proof. apply ech_mchans. Qed.

Lemma hnext_msg_cut C Cs i j o w (Ys Yr Ysa Ysb Yra : held) S0 x a m S0' x' a' m' S S' (Ψout : menv) :
  i ≠ j → dom Ys ## dom Yr → Cs ⊆ C → ech o ∈ C → ech o ∉ Cs →
  Ys !! o = Some (i, ((S0, x), (a, m))) → Yr !! edual o = Some (j, ((S0', x'), (a', m'))) →
  ¬ idle S0 → ¬ idle S0' → (idle S ↔ idle S') →
  (∀ e, e ∈ dom Ψout → holds Ys i e ∨ (e ∉ dom Ys ∧ ech e ∈ Cs)) →
  hlow i ({[o]} ∪ dom Ψout) Ys Ysa → hopen Cs (dom Ψout) Ysa Ysb → hlow j {[edual o]} Yr Yra →
  (∀ k he, Yr !! k = Some he → he.1 ≠ i) → (∀ k he, Ys !! k = Some he → he.1 ≠ j) →
  hsend_out Cs i Ys Ψout → (∀ k, k ∈ dom Yr → ech k ∉ Cs) →
  (∀ k he, Ys !! k = Some he → ech k ∈ Cs → he.2.1.1 = sres) → dom Ψout = dom Ψout →
  (∀ e en en', ech e ∈ Cs → Ψout !! e = Some en → Ψout !! edual e = Some en' → (idle en.1.1 ↔ idle en'.1.1)) →
  (∀ e en he, ech e ∈ Cs → Ψout !! e = Some en → edual e ∉ dom Ψout → Ysb !! edual e = Some he →
     (idle en.1.1 ↔ idle he.2.1.1)) → o ∉ dom Ψout →
  hnext C (EvSync i j (SSend o w)) (hforget C (Ys ∪ Yr))
    (hforget C (<[o := (i, ((S, x⁺), (m.1, m)))]> (filter (λ oe : cend * hentry, oe.1 ∉ dom Ψout) Ysb) ∪
      (<[edual o := (j, ((S', x'⁺), (m'.1, m')))]> Yra ∪ ((λ en : mentry, (j, en)) <$> Ψout)))).
Proof.
  intros Nij Hd HCs HoC HoCs Eo Eo' L0 L0' Hid Hw La Hop Lr Hri Hsj Hso HrC Hsh Hfw G4a G4b Nwo.
  pose proof Hop as [Hop1 Hop2].
  assert (dom Ysa = dom Ys) as Dsa by exact (hlow_dom _ _ _ _ La).
  assert (dom Yra = dom Yr) as Dra by exact (hlow_dom _ _ _ _ Lr).
  assert (∀ e, e ∈ dom Ψout → e ∉ dom Yr) as NwR.
  { intros e He A. destruct (Hw e He) as [B|[_ B]]; [apply (Hd e); [exact (holds_dom _ _ _ B)|done]|by apply (HrC e A)]. }
  assert (edual o ∉ dom Ψout) as Nwo' by (intros A; apply (NwR _ A); by eapply elem_of_dom_2).
  assert (o ≠ edual o) as Noo by (intros E; apply (edual_ne o); by rewrite <-E).
  assert (∀ k, k ∈ dom Ysb → k ∈ dom Ys ∨ ech k ∈ Cs) as DYsb.
  { intros k [he E]%elem_of_dom. destruct (Ysa !! k) as [he0|] eqn:F; [left; rewrite <-Dsa; by eapply elem_of_dom_2|].
    right. by destruct (Hop2 k he E F) as [? _]. }
  assert (∀ k, k ∈ dom Ysb → k ∉ dom Yr) as NbR.
  { intros k Hk A. destruct (DYsb k Hk) as [B|B]; [by apply (Hd k)|by apply (HrC k A)]. }
  assert (∀ k he, Ysa !! k = Some he → ∃ he0, Ys !! k = Some he0 ∧ he0.2.1 = he.2.1 ∧ he0.2.2.2 = he.2.2.2) as BkA.
  { intros k he E. destruct (hshD_hlow id {[ech k]} _ _ _ _ La k he E) as (he0 & ? & ? & ?); [set_solver|]. by exists he0. }
  (* the two sides of the ghost step; the ends of released channels that
     the two sides hold after the message are acquired again *)
  set (Ycb := hforget C (Ysa ∪ Yra)).
  set (U := <[o := (i, ((S, x⁺), (m.1, m)))]> (filter (λ oe : cend * hentry, oe.1 ∉ dom Ψout) Ysb) ∪
      (<[edual o := (j, ((S', x'⁺), (m'.1, m')))]> Yra ∪ ((λ en : mentry, (j, en)) <$> Ψout))).
  set (Ξn := filter (λ oe : cend * hentry, ech oe.1 ∈ Cs ∧ oe.1 ∉ dom Ys) (hforget C U)).
  set (Ξ0 := <[o := (i, ((sres, x⁺), (m.1, m)))]> (<[edual o := (j, ((sres, x'⁺), (m'.1, m')))]>
    (hmv j (dom Ψout) Ψout Ycb ∪ Ξn))).
  assert (∀ k, k ∈ dom Ysa → ¬ (ech k ∈ Cs ∧ k ∉ dom Ys)) as PA.
  { intros k Hk [_ B]. apply B. by rewrite <-Dsa. }
  assert (∀ k, k ∈ dom Yra → ¬ (ech k ∈ Cs ∧ k ∉ dom Ys)) as PR.
  { intros k Hk [B _]. rewrite Dra in Hk. by apply (HrC k Hk). }
  exists Ξ0. split.
  - exists (dom Ψout), sres, x, a, m, sres, x', a', m', (hforget C (Ysa ∪ Yr)), Ycb, (hmv j (dom Ψout) Ψout Ycb). split_and!.
    + apply hforget_lookup_Some. eexists. split; [by apply lookup_union_Some_l|]. right. by split_and!.
    + apply hforget_lookup_Some. eexists. split.
      * rewrite lookup_union_r_held; [exact Eo'|]. intros A. apply (Hd (edual o)); [done|by eapply elem_of_dom_2].
      * right. split_and!; [by rewrite ech_edual|done|done].
    + intros e He. destruct (Hw e He) as [A|[A B]].
      * destruct (decide (e ∈ dom (hforget C (Ys ∪ Yr)))) as [D|D]; [left; apply holds_hforget_r; [by apply holds_frame|done]|right].
        split; [done|]. destruct A as [en E]. apply not_elem_of_dom in D.
        apply hforget_lookup_None in D as [D|(he & E' & HKe & _)]; [by rewrite (lookup_union_Some_l _ _ _ _ E) in D|done].
      * right. split; [|set_solver]. intros Z. apply dom_hforget in Z. rewrite dom_union_L in Z.
        apply elem_of_union in Z as [Z|Z]; [done|by apply (NwR e He)].
    + apply hlow_hforget, hlow_frame; [done|done].
    + apply hlow_hforget, hlow_frame_l; [done| |by rewrite Dsa]. intros k he E Ht.
      destruct (hlow_holder _ _ _ _ _ _ La E) as (he0 & E0 & Q). apply (Hsj k he0 E0). by rewrite Q.
    + apply hmove_hmv. intros e en E He. unfold Ycb in E. apply hforget_lookup_Some in E as (he & E & Hf).
      rewrite lookup_union_l in E by (apply not_elem_of_dom; rewrite Dra; by apply NwR).
      destruct (Hw e He) as [[en0 E0]|[A _]]; [|exfalso; apply A; rewrite <-Dsa; by eapply elem_of_dom_2].
      destruct La as (_ & La2 & _). rewrite (La2 e _ E0 ltac:(right; set_solver)) in E. injection E as <-.
      pose proof Hso as Hso'. destruct (Hso' e en0 E0 He) as (Sx & ax & Ex & _ & Hax).
      exists ax. rewrite Ex. split; [done|].
      destruct Hf as [[_ [= <-]]|(_ & Hl & [= ->])]; simpl; [done|]. right. destruct Hax as [[? _]|?]; done.
    + exists Ξn. split; [|done]. intros k [he E]%elem_of_dom.
      unfold Ξn in E. apply map_lookup_filter_Some in E as [E [Hc Nk]]. simpl in Hc, Nk.
      apply hforget_lookup_Some in E as (hu & Eu & _).
      split_and!; [by apply HCs| |].
      * unfold U in Eu. apply lookup_union_Some_raw in Eu as [Eu|[_ Eu]].
        -- apply lookup_insert_Some in Eu as [[<- _]|[_ Eu]]; [exfalso; apply Nk; by eapply elem_of_dom_2|].
           apply map_lookup_filter_Some in Eu as [Eu _].
           destruct (Ysa !! k) as [ha|] eqn:Ea; [exfalso; apply Nk; rewrite <-Dsa; by eapply elem_of_dom_2|].
           destruct (Hop2 k _ Eu Ea) as (_ & B & _). apply ech_mchans. by right.
        -- apply lookup_union_Some_raw in Eu as [Eu|[_ Eu]].
           ++ apply lookup_insert_Some in Eu as [[<- _]|[_ Eu]]; [exfalso; apply HoCs; by rewrite <-ech_edual|].
              exfalso. apply (HrC k); [rewrite <-Dra; by eapply elem_of_dom_2|done].
           ++ apply lookup_fmap_Some in Eu as (en & _ & Eu). apply ech_mchans. left. by eapply elem_of_dom_2.
      * intros Z. apply dom_hforget in Z. rewrite dom_union_L in Z. apply elem_of_union in Z as [Z|Z]; [done|].
        by apply (HrC k Z).
  - simpl.
    assert (∀ k, ech k ∈ Cs ∧ k ∉ dom Ys → Ξ0 !! k = hforget C U !! k) as L0P.
    { intros k [Hc Nk]. assert (k ≠ o) as N1 by (intros ->; apply Nk; by eapply elem_of_dom_2).
      assert (k ≠ edual o) as N2 by (intros ->; apply HoCs; by rewrite <-ech_edual).
      unfold Ξ0. rewrite !lookup_insert_ne by (by apply not_eq_sym).
      rewrite lookup_union_r.
      - unfold Ξn. rewrite map_lookup_filter. destruct (hforget C U !! k); simpl; [|done].
        rewrite option_guard_True; [done|]. by split.
      - rewrite lookup_hmv. unfold Ycb. rewrite lookup_hforget, lookup_union_r.
        + assert (Yra !! k = None) as -> by (apply not_elem_of_dom; intros B; apply (HrC k); [by rewrite <-Dra|done]). done.
        + apply not_elem_of_dom. by rewrite Dsa. }
    assert (∀ k, ¬ (ech k ∈ Cs ∧ k ∉ dom Ys) → Ξ0 !! k = if decide (k = o) then Some (i, ((sres, x⁺), (m.1, m)))
      else if decide (k = edual o) then Some (j, ((sres, x'⁺), (m'.1, m')))
      else if decide (k ∈ dom Ψout) then (λ he : hentry, (j, (he.2.1, (default he.2.2.1 ((λ en : mentry, en.2.1) <$> Ψout !! k), he.2.2.2)))) <$> hforget C Ysa !! k
      else hforget C (Ysa ∪ Yra) !! k) as L0k.
    { intros k Pk. unfold Ξ0. destruct (decide (k = o)) as [->|N1]; [by rewrite lookup_insert_eq|].
      rewrite lookup_insert_ne by (by apply not_eq_sym). destruct (decide (k = edual o)) as [->|N2]; [by rewrite lookup_insert_eq|].
      rewrite lookup_insert_ne by (by apply not_eq_sym).
      assert (Ξn !! k = None) as En.
      { unfold Ξn. rewrite map_lookup_filter. destruct (hforget C U !! k); simpl; [|done].
        rewrite option_guard_False; [done|]. done. }
      rewrite (lookup_union_l _ _ _ En). rewrite lookup_hmv. unfold Ycb.
      destruct (decide (k ∈ dom Ψout)) as [Hk|Hk].
      - rewrite !lookup_hforget, lookup_union_l by (apply not_elem_of_dom; rewrite Dra; by apply NwR).
        destruct (Ysa !! k) as [he|]; simpl; [|done]. by repeat case_decide.
      - by destruct (hforget C (Ysa ∪ Yra) !! k). }
    assert (∀ k, U !! k = if decide (k = o) then Some (i, ((S, x⁺), (m.1, m)))
      else if decide (k = edual o) then Some (j, ((S', x'⁺), (m'.1, m')))
      else if decide (k ∈ dom Ψout) then (λ en : mentry, (j, en)) <$> Ψout !! k
      else (Ysb ∪ Yra) !! k) as LUk.
    { intros k. unfold U. rewrite !lookup_union, lookup_fmap.
      destruct (decide (k = o)) as [->|N1].
      { rewrite lookup_insert_eq, lookup_insert_ne by done. by destruct (Yra !! o), (Ψout !! o). }
      rewrite lookup_insert_ne by (by apply not_eq_sym). rewrite map_lookup_filter.
      destruct (decide (k = edual o)) as [->|N2].
      { rewrite lookup_insert_eq. assert (Ysb !! edual o = None) as ->.
        { apply not_elem_of_dom. intros A. apply (NbR _ A). by eapply elem_of_dom_2. }
        simpl. by destruct (Ψout !! edual o). }
      rewrite lookup_insert_ne by (by apply not_eq_sym). destruct (decide (k ∈ dom Ψout)) as [Hk|Hk].
      - assert (Yra !! k = None) as -> by (apply not_elem_of_dom; rewrite Dra; by apply NwR).
        destruct (Ysb !! k) as [he|]; simpl; [rewrite option_guard_False by (simpl; tauto)|]; by destruct (Ψout !! k).
      - assert (Ψout !! k = None) as -> by (apply not_elem_of_dom; done).
        destruct (Ysb !! k) as [he|] eqn:E; simpl.
        + rewrite option_guard_True by done. simpl. by destruct (Yra !! k).
        + by destruct (Yra !! k). }
    assert (∀ k, ech k ∈ C → hforget C U !! k = U !! k ≫= λ he, if decide (idle he.2.1.1) then None
      else Some (he.1, ((sres, he.2.1.2), he.2.2))) as LT.
    { intros k Hk. rewrite lookup_hforget. destruct (U !! k); simpl; [by rewrite decide_True|done]. }
    assert (∀ k, ech k ∉ C → hforget C U !! k = U !! k) as LTn by (intros k Hk; by rewrite hforget_lookup_ifc).
    (* the entries off o, o‾ and the payload *)
    assert (∀ k, k ∉ dom Ψout → k ≠ o → k ≠ edual o → ¬ (ech k ∈ Cs ∧ k ∉ dom Ys) →
      (∀ he', hforget C U !! k = Some he' → hforget C (Ysa ∪ Yra) !! k = Some he') ∧
      (∀ he, hforget C (Ysa ∪ Yra) !! k = Some he → hforget C U !! k = None →
         ech k ∈ C ∧ hforget C U !! edual k = None)) as Hrest.
    { intros k Hk N1 N2 Pk.
      assert (Yra !! k ≠ None → Ysa !! k = None ∧ Ysb !! k = None) as RY.
      { intros A. apply not_eq_None_Some, elem_of_dom in A. rewrite Dra in A. split.
        - apply not_elem_of_dom. rewrite Dsa. intros B. by apply (Hd k).
        - apply not_elem_of_dom. intros B. by apply (NbR k B). }
      split.
      - intros he' E. destruct (decide (ech k ∈ C)) as [HkC|HkC].
        + rewrite LT, (LUk k), !decide_False in E by done. rewrite lookup_hforget.
          destruct ((Ysb ∪ Yra) !! k) as [hu|] eqn:Eu; simpl in E; [|done].
          destruct (decide (idle hu.2.1.1)) as [Hi|Hi]; [done|]. injection E as <-.
          apply lookup_union_Some_raw in Eu as [Eu|[Eb Eu]].
          * destruct (Ysa !! k) as [ha|] eqn:Ea.
            -- destruct (Hop1 k ha Ea) as (Sk & Ek & HSk). rewrite Eu in Ek. injection Ek as ->. simpl in Hi |- *.
               rewrite (lookup_union_Some_l _ _ _ _ Ea). simpl. rewrite decide_True by done.
               destruct HSk as [(B & _)|ES].
               ++ destruct (BkA k ha Ea) as (h0 & E0 & Q1 & _). assert (ha.2.1.1 = sres) as Hs by (rewrite <-Q1; exact (Hsh k h0 E0 B)).
                  rewrite Hs. rewrite decide_False by apply sres_live. done.
               ++ rewrite <-ES. rewrite decide_False by done. done.
            -- exfalso. destruct (Hop2 k _ Eu Ea) as (B & _). apply Pk. split; [done|].
               rewrite <-Dsa. by apply not_elem_of_dom.
          * rewrite lookup_union_r.
            -- simpl. rewrite Eu. simpl. rewrite decide_True by done. by rewrite decide_False.
            -- destruct (Ysa !! k) as [ha|] eqn:Ea; [|done]. destruct (Hop1 k ha Ea) as (Sk & Ek & _). by rewrite Ek in Eb.
        + rewrite LTn, (LUk k), !decide_False in E by done. rewrite hforget_lookup_ifc by done.
          apply lookup_union_Some_raw in E as [E|[Eb E]].
          * destruct (Ysa !! k) as [ha|] eqn:Ea.
            -- destruct (Hop1 k ha Ea) as (Sk & Ek & HSk). rewrite E in Ek. injection Ek as ->.
               destruct HSk as [(B & _)| ->]; [exfalso; apply HkC, HCs, B|]. apply lookup_union_Some_l. rewrite Ea.
               by destruct ha as [? [[? ?] ?]].
            -- destruct (Hop2 k he' E Ea) as [B _]. exfalso. apply HkC, HCs, B.
          * rewrite lookup_union_r; [done|]. destruct (Ysa !! k) as [ha|] eqn:Ea; [|done].
            destruct (Hop1 k ha Ea) as (Sk & Ek & _). by rewrite Ek in Eb.
      - intros he E Hn. apply hforget_lookup_Some in E as (ha & Ea & Hfa).
        assert (ech k ∈ C) as HkC.
        { destruct (decide (ech k ∈ C)) as [|HkC]; [done|]. exfalso. rewrite LTn, (LUk k), !decide_False in Hn by done.
          apply lookup_union_None in Hn as [Hb Hra].
          apply lookup_union_Some_raw in Ea as [Ea|[_ Ea]]; [|by rewrite Hra in Ea].
          destruct (Hop1 k ha Ea) as (Sk & Ek & _). by rewrite Ek in Hb. }
        destruct Hfa as [[A _]|(_ & Hl & _)]; [done|]. split; [done|].
        rewrite LT, (LUk k), !decide_False in Hn by done.
        assert (edual k ≠ o) as Nk1 by (intros E'; apply N2; by rewrite <-E', edual_edual).
        assert (edual k ≠ edual o) as Nk2 by (intros E'; apply N1; by apply edual_inj).
        apply lookup_union_Some_raw in Ea as [Ea|[Eb0 Ea]].
        + destruct (Hop1 k ha Ea) as (Sk & Ek & HSk). rewrite lookup_union_l' in Hn by (by rewrite Ek).
          rewrite Ek in Hn. simpl in Hn. destruct (decide (idle Sk)) as [Hi|Hi]; [|done].
          destruct HSk as [(HCk & Hf & _)|ESk].
          * destruct (fchans_ends' (dom Ψout) k (proj2 (ech_mchans _ _) (or_intror Hf))) as [|Hk']; [done|].
            assert (is_Some (Ψout !! edual k)) as [en' Ek'] by (apply elem_of_dom; done).
            rewrite LT by (by rewrite ech_edual). rewrite (LUk (edual k)), !decide_False, decide_True, Ek' by done. simpl.
            rewrite decide_True; [done|].
            rewrite (G4b (edual k) en' (ha.1, ((Sk, ha.2.1.2), ha.2.2))); [exact Hi|by rewrite ech_edual|done|by rewrite edual_edual|by rewrite edual_edual].
          * exfalso. rewrite ESk in Hi. by apply Hl.
        + exfalso. assert (Ysb !! k = None) as Eb.
          { apply not_elem_of_dom. intros A. apply (NbR k A). rewrite <-Dra. by eapply elem_of_dom_2. }
          rewrite lookup_union_r in Hn by done. rewrite Ea in Hn. simpl in Hn. by rewrite decide_False in Hn. }
    apply hghost_crit.
    + intros k he' E. destruct (decide (ech k ∈ Cs ∧ k ∉ dom Ys)) as [Pk|Pk]; [by rewrite L0P|].
      destruct (decide (k = o)) as [->|N1].
      { rewrite L0k, decide_True by done. rewrite LT, LUk, decide_True in E by done. simpl in E.
        destruct (decide (idle S)); [done|by injection E as <-]. }
      destruct (decide (k = edual o)) as [->|N2].
      { rewrite L0k, decide_False, decide_True by done.
        rewrite LT, LUk, decide_False, decide_True in E by (rewrite ?ech_edual; done). simpl in E.
        destruct (decide (idle S')); [done|by injection E as <-]. }
      destruct (decide (k ∈ dom Ψout)) as [Hk|Hk]; [|rewrite L0k, !decide_False by done; by apply (proj1 (Hrest k Hk N1 N2 Pk))].
      assert (is_Some (Ψout !! k)) as [en Ek] by (apply elem_of_dom; done).
      destruct (decide (ech k ∈ C)) as [HkC|HkC].
      2:{ rewrite L0k, !decide_False, decide_True by done.
          rewrite LTn, LUk, !decide_False, decide_True, Ek in E by done. simpl in E. injection E as <-.
          rewrite hforget_lookup_ifc by done.
          destruct (Hw k Hk) as [[en0 E0]|[_ B]]; [|exfalso; apply HkC, HCs, B].
          destruct La as (_ & La2 & _). rewrite (La2 k _ E0 ltac:(right; set_solver)). simpl.
          pose proof Hso as Hso'. destruct (Hso' k en0 E0 Hk) as (Sx & ax & Ex & HS & _).
          rewrite Ek in Ex. injection Ex as ->. rewrite Ek. simpl. rewrite (HS ltac:(intros B; apply HkC, HCs, B)). by destruct en0 as [[? ?] ?]. }
      rewrite LT, LUk, !decide_False, decide_True, Ek in E by done. simpl in E.
      destruct (decide (idle en.1.1)) as [Hi|Hi]; [done|]. injection E as <-.
      destruct (Hw k Hk) as [[en0 E0]|[Nk Hc]].
      * rewrite L0k, !decide_False, decide_True by done.
        destruct La as (_ & La2 & _). rewrite lookup_hforget, (La2 k _ E0 ltac:(right; set_solver)). simpl.
        pose proof Hso as Hso'. destruct (Hso' k en0 E0 Hk) as (Sx & ax & Ex & HS & _).
        rewrite Ek in Ex. injection Ex as ->. simpl in Hi |- *.
        rewrite Ek. simpl. rewrite decide_True by done.
        assert (¬ idle en0.1.1) as Hl0.
        { destruct (decide (ech k ∈ Cs)) as [HCk|HCk].
          - pose proof (Hsh k _ E0 HCk) as Hs0. simpl in Hs0. rewrite Hs0. apply sres_live.
          - rewrite <-(HS HCk). exact Hi. }
        rewrite decide_False by done. simpl. done.
      * exfalso. apply Pk. by split.
    + intros k he E Hn. destruct (decide (ech k ∈ Cs ∧ k ∉ dom Ys)) as [Pk|Pk].
      { exfalso. rewrite L0P in E by done. by rewrite E in Hn. }
      destruct (decide (k = o)) as [->|N1].
      { split; [done|]. rewrite LT by (by rewrite ech_edual). rewrite LUk, decide_False, decide_True by done. simpl.
        rewrite LT, LUk, decide_True in Hn by done. simpl in Hn. rewrite decide_True; [done|]. rewrite <-Hid.
        by destruct (decide (idle S)). }
      destruct (decide (k = edual o)) as [->|N2].
      { split; [by rewrite ech_edual|]. rewrite edual_edual, LT by done. rewrite LUk, decide_True by done. simpl.
        rewrite LT, LUk, decide_False, decide_True in Hn by (rewrite ?ech_edual; done). simpl in Hn. rewrite decide_True; [done|].
        rewrite Hid. by destruct (decide (idle S')). }
      destruct (decide (k ∈ dom Ψout)) as [Hk|Hk]; [|rewrite L0k, !decide_False in E by done; exact (proj2 (Hrest k Hk N1 N2 Pk) he E Hn)].
      assert (edual k ≠ o) as Nk1 by (intros E'; apply N2; by rewrite <-E', edual_edual).
      assert (edual k ≠ edual o) as Nk2 by (intros E'; apply N1; by apply edual_inj).
      rewrite L0k, !decide_False, decide_True in E by done.
      apply fmap_Some in E as (hc & Ec & ->). apply hforget_lookup_Some in Ec as (ha & Ea & Hfa).
      destruct (Hw k Hk) as [[en0 E0]|[A _]]; [|exfalso; apply A; rewrite <-Dsa; by eapply elem_of_dom_2].
      destruct La as (_ & La2 & _). rewrite (La2 k _ E0 ltac:(right; set_solver)) in Ea. injection Ea as <-.
      assert (is_Some (Ψout !! k)) as [en Ek] by (apply elem_of_dom; done).
      pose proof Hso as Hso'. destruct (Hso' k en0 E0 Hk) as (Sx & ax & Ex & HS & _). rewrite Ek in Ex. injection Ex as ->.
      assert (ech k ∈ C) as HkC.
      { destruct (decide (ech k ∈ C)) as [|B]; [done|]. exfalso.
        rewrite LTn, LUk, !decide_False, decide_True, Ek in Hn by done. done. }
      split; [done|].
      rewrite LT, LUk, !decide_False, decide_True, Ek in Hn by done. simpl in Hn.
      destruct (decide (idle Sx)) as [Hi|]; [|done].
      assert (ech k ∈ Cs) as HCk.
      { destruct (decide (ech k ∈ Cs)) as [|B]; [done|]. exfalso. rewrite (HS B) in Hi.
        destruct Hfa as [[A _]|(_ & Hl & _)]; [done|by apply Hl]. }
      rewrite LT by (by rewrite ech_edual). rewrite LUk, !decide_False by done.
      destruct (decide (edual k ∈ dom Ψout)) as [Hk'|Hk'].
      * assert (is_Some (Ψout !! edual k)) as [en' Ek'] by (apply elem_of_dom; done).
        rewrite Ek'. simpl. rewrite decide_True; [done|]. rewrite <-(G4a k _ en' HCk Ek Ek'). exact Hi.
      * destruct ((Ysb ∪ Yra) !! edual k) as [hb|] eqn:Eb; simpl; [|done].
        apply lookup_union_Some_raw in Eb as [Eb|[_ Eb]].
        -- rewrite decide_True; [done|]. rewrite <-(G4b k _ hb HCk Ek Hk' Eb). exact Hi.
        -- exfalso. apply (HrC (edual k)); [rewrite <-Dra; by eapply elem_of_dom_2|by rewrite ech_edual].
Qed.

Lemma hlow_back i X (Ξ Ξ' : held) o he : hlow i X Ξ Ξ' → Ξ' !! o = Some he →
  ∃ he0, Ξ !! o = Some he0 ∧ he0.1 = he.1 ∧ he0.2.1 = he.2.1 ∧ he0.2.2.2 = he.2.2.2.
Proof.
  intros L E. destruct (hlow_holder i X Ξ Ξ' o he L E) as (he0 & E0 & H0).
  destruct (hshD_hlow id {[ech o]} i X Ξ Ξ' L o he E) as (he1 & E1 & H1 & H2); [set_solver|].
  rewrite E0 in E1. injection E1 as <-. by exists he0.
Qed.

Lemma hforget_union_l K (A B : held) : (∀ k, k ∈ dom A → ech k ∉ K) → A ∪ hforget K B = hforget K (A ∪ B).
Proof.
  intros H. apply map_eq. intros k. destruct (A !! k) as [a|] eqn:E.
  - rewrite (lookup_union_Some_l _ _ _ _ E), hforget_lookup_ifc by (apply H; by eapply elem_of_dom_2).
    by rewrite (lookup_union_Some_l _ _ _ _ E).
  - rewrite lookup_union_r by done. rewrite !lookup_hforget. by rewrite lookup_union_r by done.
Qed.

(** The held ends of a message across the cut, the sender holding Ξ1 and
    the receiver Ξ2 (either side of the composite): the receiver's
    arrivals meet Q-Recv, the new cut pairs up to idleness, and the
    composite's synchronisation goes from the forgotten held ends before
    to the forgotten held ends after. *)
Lemma msg_cut_sn T1 T2 (q1 q2 : config) (Ξ1 Ξ2 Ξ1' Ξ2a Ξ2' : held) (K K' K2 C : gset chan) (E2 : senv)
    i j o w S0 x aa ma ξ U Sc S0' a'' m'' ξ' U' Sc' (Ψv Ψr Ψout : menv) (Θe Σe : senv) :
  hok T1 q1 Ξ1 → hok T2 q2 Ξ2 → hcut K Ξ1 Ξ2 → dom Ξ1 ## dom Ξ2 → i ≠ j →
  (∀ k he, Ξ2 !! k = Some he → he.1 ≠ i) → (∀ k he, Ξ1 !! k = Some he → he.1 ≠ j) →
  (∀ k, k ∈ dom Ξ1 → edual k ∈ dom Ξ2 → ech k ∈ K) → K ## q1.1 → q1.1 ## q2.1 →
  (∀ k, k ∈ dom Ξ2 → ech k ∉ q1.1) → (∀ k, k ∈ dom Ξ1 → ech k ∉ q2.1) →
  ech o ∈ K → ech o ∉ q2.1 →
  Ξ1 !! o = Some (i, ((S0, x), (aa, ma))) → unfoldS S0 = SSeq (SSnd ξ U) Sc →
  Ξ2 !! edual o = Some (j, ((S0', x‾), (a'', m''))) → unfoldS S0' = SSeq (SRcv ξ' U') Sc' →
  delete o (hifc q1.1 Ξ1) = Ψv ∪ Ψr → mproj Ψout = mproj Ψv ∪ Θe →
  (∀ o', o' ∈ dom Θe ↔ o' ∈ dom Ψout ∧ ech o' ∈ q1.1) → ifc_send (mproj (hifc q1.1 Ξ1)) Σe Θe →
  mproj (hifc (q1.1 ∖ mchans (dom Ψout)) Ξ1') = <[o := (Sc, x⁺)]> (mproj Ψr ∪ Σe) →
  hsend_out q1.1 i Ξ1 Ψout → hsnd q1.1 (dom Ψout) i o Ξ1 Ξ1' →
  (∀ e S y S' y', Θe !! e = Some (S, y) → (Σe ∪ Θe) !! edual e = Some (S', y') → ssub (dual S) S') →
  (∀ e en en', ech e ∈ q1.1 → e ∈ dom Ξ1 → Ψout !! e = Some en → (hview Ξ1' ∪ Ψout) !! edual e = Some en' →
     tpair en.2.2 en'.2.2) →
  (∀ e en, ech e ∈ q1.1 → e ∉ dom Ξ1 → Ψout !! e = Some en → fle en.2.1 en.2.2.1 ∧ is_Some en.2.2.1) →
  (∀ e en, ech e ∈ q1.1 → e ∉ dom Ξ1 → Ψout !! e = Some en → idle en.1.1 ∨
     ∀ en', (hview Ξ1' ∪ Ψout) !! edual e = Some en' → tpair en.2.2 en'.2.2) →
  hlow j {[edual o]} Ξ2 Ξ2a → Ξ2a = hlmax j {[edual o]} Ξ2 →
  (∀ k, k ∈ dom E2 → k ∈ dom Ξ2) → K2 = ifc_closed E2 (mproj Ψout) → set_map ech (dom Ψout) ## q2.1 →
  C = K ∪ (q1.1 ∪ q2.1) → C = (K' ∪ K2) ∪ ((q1.1 ∖ mchans (dom Ψout)) ∪ q2.1) →
  Ξ2' = hforget K2 (<[edual o := (j, ((Sc', (x‾)⁺), (m''.1, m'')))]> Ξ2a ∪ ((λ en : mentry, (j, en)) <$> Ψout)) →
  (mwf Ψout ∧ (∀ o' en, Ψout !! o' = Some en → is_Some en.2.2.1) ∧
   mrecv_ok (<[edual o := ((Sc', (x‾)⁺), (m''.1, m''))]> (hview Ξ2)) Ψout ∧ hrecv K2 j (edual o) Ψout Ξ2 Ξ2') ∧
  hcut K' Ξ1' Ξ2' ∧ (∀ k, k ∈ dom Ξ1' → k ∉ dom Ξ2') ∧
  hnext C (EvSync i j (SSend o w)) (hforget K (Ξ1 ∪ Ξ2)) (hforget K' (Ξ1' ∪ Ξ2')).
Proof.
  intros Hk1 Hk2 Hc0 Hdis Nij Hri Hsj Hcutof HKq1 HCC D2q1 D1q2 HoK Hn2 LΞ1 U1 LΞ2 U2 Edel HΨo HΘe Hss EΣ1
    Hso Hnx Hssd Htsum Hbnd Hpairs Hlow2 E2a HE2 EK2 HdjΨ EC EC' EΞ2'.
  assert (ech o ∉ q1.1) as Hn1 by set_solver.
  pose proof Hso as Hso2.
  destruct Hnx as (S0a & xa & ab & mb & ξa & Ua & Sa & Ξ1a & Ξ1b & Ea & Uea & Hwa & La & Rb & EΞ1').
  rewrite LΞ1 in Ea. injection Ea as ES0 Ex Ea Em. subst S0a xa ab mb.
  rewrite U1 in Uea. injection Uea as Eξ EU' ES'. subst ξa Ua Sa.
  assert (o ∈ dom Ξ1) as Hd1o by (by eapply elem_of_dom_2).
  assert (edual o ∈ dom Ξ2) as Hd2o by (by eapply elem_of_dom_2).
  assert (mpair ((S0, x), (aa, ma)) ((S0', x‾), (a'', m''))) as Hp0.
  { apply (mpairi_live _ _ (Hc0 o _ _ HoK LΞ1 LΞ2)). simpl. by apply (idle_unfold_ne _ _ U1). }
  assert (idle Sc ↔ idle Sc') as Hid.
  { exact (mpair_idle _ _ (mpair_msg S0 x aa ma ξ U Sc S0' (x‾) a'' m'' ξ' U' Sc' (x⁺) ((x‾)⁺) Hp0 U1 U2)). }
  assert (o ∉ dom Ψout) as NoΨ.
  { rewrite <-dom_mproj, HΨo, dom_union_L, dom_mproj, elem_of_union. intros [A|A].
    - assert (o ∈ dom (Ψv ∪ Ψr)) as B by (rewrite dom_union_L; set_solver). rewrite <-Edel, dom_delete_L in B. set_solver.
    - apply Hn1. by apply HΘe. }
  destruct Hss as [_ [HΣe Hss3]].
  (* the payload ends *)
  assert (∀ e en', Ψout !! e = Some en' →
    (∃ en, Ξ1 !! e = Some (i, en) ∧ en'.1.2 = en.1.2 ∧ en'.2.2 = en.2.2 ∧ (ech e ∉ q1.1 → en'.1.1 = en.1.1) ∧
       (idle en.1.1 ∧ fle en'.2.1 en.2.2.1 ∨ flt en'.2.1 en.2.1)) ∨ (e ∉ dom Ξ1 ∧ ech e ∈ q1.1)) as LΨ.
  { intros e0 en' E0. assert (e0 ∈ dom Ψout) as He0 by (by eapply elem_of_dom_2).
    destruct (Hwa e0 He0) as [[en Ew]|R]; [left|by right].
    destruct (Hso2 e0 en Ew He0) as (S5 & a0 & Eo & H5 & H6). rewrite Eo in E0.
    injection E0 as <-. exists en. split_and!; [done|done|done|exact H5|exact H6]. }
  assert (∀ k en, ech k ∈ q1.1 → Ψout !! k = Some en → Θe !! k = Some en.1) as Θof.
  { intros k en Hk E. exact (send_theta _ _ _ _ _ _ _ k en Edel HΨo Hk E). }
  assert (∀ k en, ech k ∈ q1.1 → Ψout !! k = Some en → (Σe ∪ Θe) !! k = Some en.1) as ΣΘ.
  { intros k en Hk E. rewrite lookup_union_r; [by apply Θof|]. apply not_elem_of_dom. intros B.
    apply HΣe in B as [_ B]. apply B. apply elem_of_dom. eexists. by apply Θof. }
  assert (∀ k he, k ≠ o → ech k ∈ q1.1 → edual k ∈ dom Θe → Ξ1' !! k = Some he → Σe !! k = Some he.2.1) as Σof.
  { intros k he Nk Hk Hd E. apply (send_sigma q1.1 (q1.1 ∖ mchans (dom Ψout)) Ξ1 Ξ1' o Sc (x⁺) Ψv Ψr Σe k he Edel EΣ1 Nk Hk); [|done].
    intros [_ A]%elem_of_difference. apply A. unfold mchans. apply elem_of_map. exists (edual k).
    split; [by rewrite ech_edual|]. apply HΘe in Hd as [Hd _]. done. }
  assert (∀ e en S5 y5, ech e ∈ q1.1 → Ψout !! e = Some en → (Σe ∪ Θe) !! edual e = Some (S5, y5) →
    ssub (dual en.1.1) S5) as Hdu.
  { intros e en S5 y5 He E E'. destruct en as [[S6 x6] fm6]. exact (Hssd e S6 x6 S5 y5 (Θof e _ He E) E'). }
  assert (∀ e en S5 y5, ech e ∈ q1.1 → Ψout !! e = Some en → (Σe ∪ Θe) !! edual e = Some (S5, y5) →
    (idle en.1.1 ↔ idle S5)) as Hdi.
  { intros e en S5 y5 He E E'. rewrite <-(idle_dual_f en.1.1). apply idle_ssub. exact (Hdu e en S5 y5 He E E'). }
  assert (∀ k, k ∈ dom Ψout → k ∈ dom Ψout) as WΨ by (intros k A; done).
  (* the sender's held ends after its offer *)
  assert (∀ k he, Ξ1b !! k = Some he →
    (∃ he0, Ξ1 !! k = Some he0 ∧ he0.1 = he.1 ∧ he0.2.1.2 = he.2.1.2 ∧ he0.2.2.2 = he.2.2.2 ∧
       (¬ (ech k ∈ q1.1 ∧ ech k ∈ mchans (dom Ψout)) → he0.2.1.1 = he.2.1.1)) ∨
    (Ξ1 !! k = None ∧ ech k ∈ q1.1 ∧ ech k ∈ mchans (dom Ψout) ∧ k ∉ dom Ψout)) as Hb.
  { intros k he E. pose proof Rb as [R1 R2]. destruct (Ξ1a !! k) as [ha|] eqn:Ea.
    - left. destruct (R1 k ha Ea) as (Sk & Ek & HSk). rewrite E in Ek. injection Ek as ->.
      destruct (hlow_back _ _ _ _ _ _ La Ea) as (he0 & E0 & Q1 & Q2 & Q3).
      exists he0. simpl. split_and!; [done|done|by rewrite Q2|done|].
      intros Nk. destruct HSk as [(A & B & _)| ->]; [exfalso; apply Nk; split; [done|apply ech_mchans; by right]|by rewrite Q2].
    - right. destruct (R2 k he E Ea) as (A1 & A2 & A3).
      split_and!; [|done|apply ech_mchans; by right|done]. apply not_elem_of_dom. rewrite <-(hlow_dom _ _ _ _ La). by apply not_elem_of_dom. }
  assert (∀ k, k ∈ dom Ξ1' → k ∉ dom Ψout) as Nf1'.
  { intros k Hk A. rewrite EΞ1' in Hk. apply elem_of_dom in Hk as [he Hk].
    apply lookup_insert_Some in Hk as [[<- _]|[_ Hk]]; [by apply NoΨ, WΨ|].
    apply map_lookup_filter_Some in Hk as [_ B]. simpl in B. done. }
  assert (∀ k, k ∈ dom Ξ1' → k ∉ dom Ξ2) as D12'.
  { intros k Hk A. rewrite EΞ1' in Hk. apply elem_of_dom in Hk as [he Hk].
    apply lookup_insert_Some in Hk as [[<- _]|[_ Hk]]; [exact (Hdis o Hd1o A)|].
    apply map_lookup_filter_Some in Hk as [Hk _].
    destruct (Hb k he Hk) as [(he0 & E0 & _)|(_ & B & _)]; [apply (Hdis k); [by eapply elem_of_dom_2|done]|by apply (D2q1 k A)]. }
  assert (∀ k, k ∈ dom Ξ1' → ech k ∉ K2) as NK2.
  { intros k Hk A. rewrite EK2 in A. unfold ifc_closed in A. apply elem_of_map in A as (u & Eu & Hu).
    apply elem_of_filter in Hu as [Hu2 Hu1]. rewrite !dom_mproj in Hu1, Hu2.
    apply ech_eq in Eu as [Eu|Eu]; subst u.
    - by apply (Nf1' k Hk).
    - rewrite edual_edual in Hu2. destruct Hu2 as [B|B]; [|by apply (Nf1' k Hk)].
      apply (D12' k Hk). by apply HE2. }
  (* the receiver's arrivals *)
  assert (mwf Ψout) as Hmwf.
  { intros e en E. destruct (LΨ e en E) as [(en0 & E0 & Q1 & Q2 & Q3 & Q4)|(Ne & Ce)].
    - destruct (hk_cap Hk1 e en0) as (_ & C1 & _); [unfold hview; by rewrite lookup_fmap, E0|].
      rewrite Q2. destruct Q4 as [[_ ?]|Q4]; [done|]. eapply fle_trans; [apply flt_fle, Q4|done].
    - by destruct (Hbnd e en Ce Ne E). }
  assert (∀ o' en, Ψout !! o' = Some en → is_Some en.2.2.1) as Hbd.
  { intros e en E. destruct (LΨ e en E) as [(en0 & E0 & Q1 & Q2 & _)|(Ne & Ce)].
    - rewrite Q2. destruct (hk_cap Hk1 e en0) as (_ & _ & C2); [unfold hview; by rewrite lookup_fmap, E0|]. done.
    - by destruct (Hbnd e en Ce Ne E). }
  assert (mrecv_ok (<[edual o := ((Sc', (x‾)⁺), (m''.1, m''))]> (hview Ξ2)) Ψout) as Hmr.
  { intros e en en' E E'. destruct (LΨ e en E) as [(en0 & E0 & Q1 & Q2 & Q3 & _)|(Ne & Ce)].
    - apply lookup_union_Some_raw in E' as [A|[A0 A]].
      + apply lookup_insert_Some in A as [[Eeo _]|[_ A]].
        * exfalso. apply edual_inj in Eeo. subst e. apply NoΨ. by eapply elem_of_dom_2.
        * unfold hview in A. rewrite lookup_fmap in A. apply fmap_Some in A as (h2 & A & ->).
          assert (ech e ∈ K) as HK0 by exact (Hcutof e (elem_of_dom_2 _ _ _ E0) (elem_of_dom_2 _ _ _ A)).
          assert (ech e ∉ q1.1) as Nq by set_solver.
          specialize (Q3 Nq). apply (mpairi_shape en0 h2.2 en h2.2); [|done|by rewrite Q2|done|exact (Hc0 e _ _ HK0 E0 A)].
          destruct en as [[S5 y5] fm5], en0 as [[S6 y6] fm6]. simpl in *. by rewrite Q1, Q3.
      + destruct (LΨ _ _ A) as [(en1 & E1 & R1 & R2 & _)|(Ne' & Ce')].
        * assert (ech e ∈ q1.1) as Hk1' by (apply (hk_both T1 q1 Ξ1 e Hk1); by eapply elem_of_dom_2).
          left. split.
          -- rewrite Q2, R2. apply (hk_tsum Hk1 e en0 en1); [done|unfold hview; by rewrite lookup_fmap, E0|unfold hview; by rewrite lookup_fmap, E1].
          -- destruct en' as [[S6 y6] fm6]. apply (Hdu e en S6 y6 Hk1' E). exact (ΣΘ (edual e) _ ltac:(by rewrite ech_edual) A).
        * exfalso. apply Ne'. apply (hk_restr Hk1 e); [by rewrite <-(ech_edual e)|by eapply elem_of_dom_2].
    - apply lookup_union_Some_raw in E' as [A|[A0 A]].
      + exfalso. apply lookup_insert_Some in A as [[Eeo _]|[_ A]].
        * apply edual_inj in Eeo. subst e. by apply Hn1.
        * unfold hview in A. rewrite lookup_fmap in A. apply fmap_Some in A as (h2 & A & _).
          apply (D2q1 (edual e)); [by eapply elem_of_dom_2|by rewrite ech_edual].
      + destruct (LΨ _ _ A) as [(en1 & E1 & _)|(Ne' & Ce')].
        * exfalso. apply Ne. rewrite <-(edual_edual e). apply (hk_restr Hk1 (edual e)); [by rewrite ech_edual|by eapply elem_of_dom_2].
        * assert (idle en.1.1 ↔ idle en'.1.1) as Ie.
          { destruct en' as [[S6 y6] fm6]. apply (Hdi e en S6 y6 Ce E). exact (ΣΘ (edual e) _ Ce' A). }
          destruct (Hpairs e en Ce Ne E) as [Ii|Tp]; [right; split; [done|by apply Ie]|left].
          split.
          -- apply Tp. rewrite lookup_union_r; [done|]. unfold hview. rewrite lookup_fmap.
             assert (Ξ1' !! edual e = None) as ->; [|done]. apply not_elem_of_dom. intros B. apply (Nf1' _ B). by eapply elem_of_dom_2.
          -- destruct en' as [[S6 y6] fm6]. apply (Hdu e en S6 y6 Ce E). exact (ΣΘ (edual e) _ Ce' A). }
  assert (hrecv K2 j (edual o) Ψout Ξ2 Ξ2') as Hrv.
  { exists S0', (x‾), a'', m'', ξ', U', Sc', Ξ2a. by split_and!. }
  (* the new cut *)
  assert (hcut K' Ξ1' Ξ2') as Hcut'.
  { intros k he he' _ F1 F2. pose proof F1 as F1'. rewrite EΞ1' in F1.
    assert (ech k ∉ K2) as Nk2 by (apply NK2; by eapply elem_of_dom_2).
    rewrite EΞ2', hforget_lookup_ifc in F2 by (by rewrite ech_edual).
    destruct (decide (k = o)) as [->|Nk].
    - rewrite lookup_insert_eq in F1. injection F1 as <-.
      apply lookup_union_Some_raw in F2 as [F2|[F2 _]]; [|by rewrite lookup_insert_eq in F2].
      rewrite lookup_insert_eq in F2. injection F2 as <-. simpl. left.
      exact (mpair_msg S0 x aa ma ξ U Sc S0' (x‾) a'' m'' ξ' U' Sc' (x⁺) ((x‾)⁺) Hp0 U1 U2).
    - rewrite lookup_insert_ne in F1 by (by apply not_eq_sym). apply map_lookup_filter_Some in F1 as [F1 Nkw]. simpl in Nkw.
      apply lookup_union_Some_raw in F2 as [F2|[N2 F2]].
      + rewrite lookup_insert_ne in F2 by (intros E; apply Nk; by apply edual_inj).
        destruct (hlow_back _ _ _ _ _ _ Hlow2 F2) as (he1 & Eh1 & P1 & P2 & P3).
        destruct (Hb k he F1) as [(he0 & E0 & Q1 & Q2 & Q3 & Q4)|(Nk1 & Ck & _)].
        * assert (ech k ∈ K) as HK0 by exact (Hcutof k (elem_of_dom_2 _ _ _ E0) (elem_of_dom_2 _ _ _ Eh1)).
          assert (ech k ∉ q1.1) as Nq by set_solver.
          apply (mpairi_shape he0.2 he1.2); [|exact P2|exact Q3|exact P3|exact (Hc0 k _ _ HK0 E0 Eh1)].
          assert (he0.2.1.1 = he.2.1.1) as Q5 by (apply Q4; tauto).
          destruct he0 as [t0 [[S6 y6] fm6]], he as [t5 [[S5 y5] fm5]]. simpl in *. by rewrite Q2, Q5.
        * exfalso. apply (D2q1 (edual k)); [by eapply elem_of_dom_2|by rewrite ech_edual].
      + rewrite lookup_fmap in F2. apply fmap_Some in F2 as (en & F2 & ->). simpl.
        destruct (Hb k he F1) as [(he0 & E0 & Q1 & Q2 & Q3 & Q4)|(Nk1 & Ck & Fk & _)].
        * destruct (LΨ _ _ F2) as [(en1 & Eb & R1 & R2 & _)|(Nb & Cb)].
          -- assert (ech k ∈ q1.1) as Hk1' by (apply (hk_both T1 q1 Ξ1 k Hk1); by eapply elem_of_dom_2).
             assert (edual k ∈ dom Θe) as Hdk by (apply elem_of_dom; eexists; apply (Θof (edual k) en); [by rewrite ech_edual|done]).
             pose proof (Σof k he Nk Hk1' Hdk F1') as Sk.
             left. apply mpair_sym. split.
             ++ apply (Htsum (edual k) en he.2); [by rewrite ech_edual|by eapply elem_of_dom_2|done|].
                rewrite edual_edual. apply lookup_union_Some_l. unfold hview. by rewrite lookup_fmap, F1'.
             ++ destruct he as [t5 [[S5 y5] fm5]]. apply (Hdu (edual k) en S5 y5); [by rewrite ech_edual|done|].
                rewrite edual_edual. by apply lookup_union_Some_l.
          -- exfalso. apply Nb. apply (hk_restr Hk1 k); [by rewrite <-(ech_edual k)|by eapply elem_of_dom_2].
        * assert (edual k ∈ dom Θe) as Hdk by (apply elem_of_dom; eexists; apply (Θof (edual k) en); [by rewrite ech_edual|done]).
          pose proof (Σof k he Nk Ck Hdk F1') as Sk.
          assert (edual k ∉ dom Ξ1) as Nek.
          { intros B. apply not_elem_of_dom in Nk1. apply Nk1. rewrite <-(edual_edual k).
            apply (hk_restr Hk1); [by rewrite ech_edual|done]. }
          destruct (Hpairs (edual k) en ltac:(by rewrite ech_edual) Nek F2) as [Ii|Tp].
          -- right. split; [|exact Ii]. destruct he as [t5 [[S5 y5] fm5]]. simpl in *.
             apply (Hdi (edual k) en S5 y5); [by rewrite ech_edual|done| |done]. rewrite edual_edual. by apply lookup_union_Some_l.
          -- left. apply mpair_sym. split.
             ++ apply Tp. rewrite edual_edual. apply lookup_union_Some_l. unfold hview. by rewrite lookup_fmap, F1'.
             ++ destruct he as [t5 [[S5 y5] fm5]]. apply (Hdu (edual k) en S5 y5); [by rewrite ech_edual|done|].
                rewrite edual_edual. by apply lookup_union_Some_l. }
  assert (∀ k, k ∈ dom Ξ1' → k ∉ dom Ξ2') as D12''.
  { intros k Hk A. rewrite EΞ2' in A. apply dom_hforget in A. rewrite dom_union_L, dom_insert_L, dom_fmap_L in A.
    apply elem_of_union in A as [A|A]; [apply elem_of_union in A as [A|A]|].
    - apply elem_of_singleton in A as ->. by apply (D12' _ Hk).
    - apply (D12' _ Hk). by rewrite <-(hlow_dom _ _ _ _ Hlow2).
    - apply (Nf1' _ Hk). done. }
  split_and!; [done|done|exact Hmr|exact Hrv|exact Hcut'|exact D12''|].
  (* the composite's synchronisation *)
  assert (∀ k he, (Ξ1 ∪ Ξ2) !! k = Some he → ech k ∈ q1.1 ∪ q2.1 → ech k ∉ K → he.2.1.1 = sres) as Sh0.
  { intros k [t [[S5 y5] fm5]] E Hk _. apply lookup_union_Some_raw in E as [E|[_ E]]; apply elem_of_union in Hk as [Hk|Hk].
    - exact (hk_shape Hk1 k t S5 y5 fm5 Hk E).
    - exfalso. apply (D1q2 k); [by eapply elem_of_dom_2|done].
    - exfalso. apply (D2q1 k); [by eapply elem_of_dom_2|done].
    - exact (hk_shape Hk2 k t S5 y5 fm5 Hk E). }
  assert (hforget K (Ξ1 ∪ Ξ2) = hforget C (Ξ1 ∪ Ξ2)) as F0 by (rewrite EC; symmetry; by apply hforget_sres_ext).
  set (V2 := <[edual o := (j, ((Sc', (x‾)⁺), (m''.1, m'')))]> Ξ2a ∪ ((λ en : mentry, (j, en)) <$> Ψout)).
  assert (hforget K' (Ξ1' ∪ Ξ2') = hforget C (Ξ1' ∪ V2)) as F1.
  { rewrite EΞ2'. fold V2. rewrite hforget_union_l by exact NK2. rewrite hforget_hforget, EC'.
    symmetry. apply hforget_sres_ext. intros k he E Hk _. apply lookup_union_Some_raw in E as [E|[_ E]].
    - rewrite EΞ1' in E. apply lookup_insert_Some in E as [[<- _]|[_ E]]; [exfalso; set_solver|].
      apply map_lookup_filter_Some in E as [E _].
      destruct (Hb k he E) as [(he0 & E0 & Q1 & Q2 & Q3 & Q4)|(_ & Ck & Fk & _)].
      + apply elem_of_union in Hk as [Hk|Hk]; [|exfalso; apply (D1q2 k); [by eapply elem_of_dom_2|done]].
        apply elem_of_difference in Hk as [Hk Hk'].
        assert (he0.2.1.1 = he.2.1.1) as <- by (apply Q4; tauto).
        destruct he0 as [t0 [[S6 y6] fm6]]. exact (hk_shape Hk1 k t0 S6 y6 fm6 Hk E0).
      + exfalso. set_solver.
    - unfold V2 in E. apply lookup_union_Some_raw in E as [E|[_ E]].
      + apply lookup_insert_Some in E as [[<- _]|[_ E]]; [exfalso; rewrite ech_edual in Hk; set_solver|].
        destruct (hlow_back _ _ _ _ _ _ Hlow2 E) as (he1 & E1 & P1 & P2 & P3).
        apply elem_of_union in Hk as [Hk|Hk]; [exfalso; apply (D2q1 k); [by eapply elem_of_dom_2|set_solver]|].
        rewrite <-P2. destruct he1 as [t1 [[S6 y6] fm6]]. exact (hk_shape Hk2 k t1 S6 y6 fm6 Hk E1).
      + rewrite lookup_fmap in E. apply fmap_Some in E as (en & E & ->). exfalso.
        assert (ech k ∈ mchans (dom Ψout)) as Fk.
        { unfold mchans. apply elem_of_map. exists k. split; [done|]. by eapply elem_of_dom_2. }
        apply elem_of_union in Hk as [Hk|Hk]; [set_solver|].
        apply (HdjΨ (ech k)); [apply elem_of_map; exists k; split; [done|by eapply elem_of_dom_2]|done]. }
  rewrite F0, F1. unfold V2. rewrite EΞ1'.
  apply (hnext_msg_cut C q1.1 i j o w Ξ1 Ξ2 Ξ1a Ξ1b Ξ2a S0 x aa ma S0' (x‾) a'' m'' Sc Sc' Ψout).
  - done.
  - exact Hdis.
  - rewrite EC. set_solver.
  - rewrite EC. set_solver.
  - done.
  - done.
  - done.
  - by apply (idle_unfold_ne _ _ U1).
  - by apply (idle_unfold_ne _ _ U2).
  - exact Hid.
  - exact Hwa.
  - exact La.
  - exact Rb.
  - exact Hlow2.
  - exact Hri.
  - exact Hsj.
  - exact Hso.
  - exact D2q1.
  - intros k [t [[S5 y5] fm5]] E Hk. exact (hk_shape Hk1 k t S5 y5 fm5 Hk E).
  - by symmetry.
  - intros e en en' He E E'. destruct en' as [[S6 y6] fm6]. apply (Hdi e en S6 y6 He E). exact (ΣΘ (edual e) _ ltac:(by rewrite ech_edual) E').
  - intros e en he He E Nw Eb. assert (edual e ∈ dom Ξ1') as Hd'.
    { rewrite EΞ1'. apply elem_of_dom. exists he. rewrite lookup_insert_ne by (intros A; apply Hn1; by rewrite A, ech_edual).
      apply map_lookup_filter_Some. by split. }
    apply elem_of_dom in Hd' as [he' Ed']. assert (he' = he) as ->.
    { rewrite EΞ1', lookup_insert_ne in Ed' by (intros A; apply Hn1; by rewrite A, ech_edual).
      apply map_lookup_filter_Some in Ed' as [Ed' _]. rewrite Ed' in Eb. by injection Eb. }
    assert (Σe !! edual e = Some he.2.1) as Sk.
    { apply (Σof (edual e) he); [intros A; apply Hn1; by rewrite <-A, ech_edual|by rewrite ech_edual| |done].
      rewrite edual_edual. apply elem_of_dom. eexists. by apply Θof. }
    destruct he as [t5 [[S5 y5] fm5]]. apply (Hdi e en S5 y5 He E). by apply lookup_union_Some_l.
  - intros A. by apply NoΨ, WΨ.
Qed.

Section cmsg.
  Context (κ : ctable) (cm : option mode) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel).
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
  Local Lemma hok1 N : cm = Some N → hok T q1 Ξ1.
  Proof. intros Hcm. pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hok2 N : cm = Some N → hok TUnit q2 Ξ2.
  Proof. intros Hcm. pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hcut0 N : cm = Some N → hcut K Ξ1 Ξ2.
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
    ∃ Ξ', htau cm W1 (EvSync i j (SSend o w)) qc (qc.1, <[j := f']> (<[i := e']> qc.2)) (hforget K (Ξ1 ∪ Ξ2)) Ξ' ∧
      mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (qc.1, <[j := f']> (<[i := e']> qc.2)).
  Proof.
    intros Hi Hj He Hf.
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & S1s & _)).
    pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & S2r & _)).
    assert (ech o ∉ q1.1 → istep q1 (EvOffer i (SSend o w)) (q1.1 ∖ sentc (SSend o w), <[i := e']> q1.2)) as St1.
    { intros N1. rewrite (surjective_pairing q1) at 1. eapply p_act_session; [exact Hi|exact He|simpl; clear -N1; set_solver]. }
    assert (ech o ∉ q2.1 → istep q2 (EvOffer j (SRecv (edual o) w)) (q2.1 ∖ sentc (SRecv (edual o) w), <[j := f']> q2.2)) as St2.
    { intros N2. rewrite (surjective_pairing q2) at 1. eapply p_act_session; [exact Hj|exact Hf|simpl; rewrite ech_edual; clear -N2; set_solver]. }
    assert (ech o ∉ q1.1) as Hn1.
    { intros Ho. destruct (S2r _ _ _ _ (St2 ltac:(clear -Ho HCC; set_solver))) as (S0 & x & fm & m & U & S & Hl & _).
      apply lk2, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, HKD, ech_edual in Hl. clear -Hl Ho HC1; set_solver. }
    assert (ech o ∉ q2.1) as Hn2.
    { intros Ho. destruct (S1s _ _ _ _ (St1 Hn1)) as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ' & Hl & _).
      apply lk1, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union in Hl. clear -Hl Ho HC2; set_solver. }
    destruct (S1s _ _ _ _ (St1 Hn1)) as (S0 & x & fm & m & U & Sc & Ψv & Ψr & Θe & Σe & Ψout & Ξ1' &
      L1 & U1 & Dvr & Edel & HΘe & Hss & HΨo & EΣ1 & Hcnt & AV & AP).
    destruct (S2r _ _ _ _ (St2 Hn2)) as (S0' & x' & fm' & m' & U' & Sc' & L2 & U2 & HX7 & AR).
    pose proof (send_exact_hifc _ _ _ _ _ _ _ Edel HΨo HΘe) as HΘx.
    rewrite (sscope_set _ _ _ _ HΘx) in EΣ1, AP.
    simpl in EΣ1, AP, AR. rewrite ?difference_empty_L in AR. rewrite E2 in AR.
    pose proof (lk1 _ _ _ L1) as L1s. pose proof (lk2 _ _ _ L2) as L2s.
    assert (ech o ∈ K) as HoK.
    { apply elem_of_dom_2, elem_of_chans_of in L1s as A. apply elem_of_dom_2, elem_of_chans_of in L2s as B.
      rewrite chans_of_union in A, B. rewrite HKD, ech_edual in B. clear -A B H12 H1C H2C; set_solver. }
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
    { intros N Ecm. destruct (mpairi_live _ _ (hcut0 N Ecm o _ _ HoK LΞ1 LΞ2)) as [_ Hp]; [simpl; by apply (idle_unfold_ne _ _ U1)|].
      simpl in Hp. destruct (pdual_snd _ _ _ _ _ _ _ _ Hp U1 U2) as (_ & ? & ?). done. }
    rewrite (pt_dual_shift 1 x) in AR.
    set (Σv := mproj Ψv). set (Σr := mproj Ψr).
    assert (Σv ##ₘ Σr) as Dvr' by (by apply mdisj).
    assert (delete o (Σ1 ∪ ΣC) = Σv ∪ Σr) as Edel'.
    { unfold Σv, Σr. rewrite <-mproj_union, <-Edel, mproj_delete, E1. done. }
    rewrite E1 in Hss.
    assert (∀ o', o' ∈ dom Θe → ech o' ∈ q1.1) as HΘe' by (intros o' Ho'; by apply HΘe).
    pose proof (msg_ifc_matches Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o S0 x Lcs Σv Σr Θe Σe Dvr' Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hok.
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
    set (K2 := ifc_closed E2' (mproj Ψout)).
    set (Ξ2' := hforget K2 (<[edual o := (j, ((Sc', (x⁺)‾), (fm'.2.1, fm'.2)))]> Ξ2a ∪ ((λ en : mentry, (j, en)) <$> Ψout))).
    assert (edual o ∈ dom Ξ2) as Hd2o by (by eapply elem_of_dom_2).
    assert (o ∈ dom Ξ1) as Hd1o by (by eapply elem_of_dom_2).
    assert (set_map ech (dom Ψout) ## q2.1) as HdjΨ.
    { rewrite <-dom_mproj, HΨo. exact Hdj. }
    assert (mproj (hifc (q2.1 ∪ ifc_closed E2' (mproj Ψout)) Ξ2') = recv_env E2' (mproj Ψout)) as Eenv2.
    { unfold Ξ2'. rewrite hifc_hforget by (unfold K2; clear; set_solver). unfold E2'. rewrite <-E2. rewrite <-(pt_dual_shift 1 x).
      apply (recv_env_held j (edual o) Ψout Ξ2 Ξ2a q2.1 Sc' (x‾) fm'.2); [done|done|done|by rewrite ech_edual|done|].
      rewrite E2, HΨo. rewrite (pt_dual_shift 1 x). exact Hok. }
    assert (dom Ψout = dom Σv ∪ dom Θe) as DΨo by (rewrite <-dom_mproj, HΨo; apply dom_union_L).
    assert (mchans (dom Ψout) = set_map ech (dom Σv ∪ dom Θe)) as Efc by (unfold mchans; by rewrite DΨo).
    assert (o ∉ dom Ψout) as NoΨ.
    { rewrite DΨo, elem_of_union. intros [A|A].
      - assert (o ∈ dom (delete o (Σ1 ∪ ΣC))) as B by (rewrite Edel', dom_union_L; clear -A; set_solver).
        rewrite dom_delete_L in B. clear -B; set_solver.
      - apply Hn1, HΘe', A. }
    rewrite ?Efc in EΣ1, AP. unfold mchans in EΣ1, AP. rewrite ?DΨo in EΣ1, AP.
    destruct fm' as [a'' m''].
    set (q1' := (q1.1 ∖ set_map ech (dom Σv ∪ dom Θe), <[i := e']> q1.2)).
    set (q2' := (q2.1 ∪ ifc_closed E2' (Σv ∪ Θe), <[j := f']> q2.2)).
    (* the facts at mode [Some N] *)
    assert (∀ N, cm = Some N →
      (mwf Ψout ∧ (∀ o' en, Ψout !! o' = Some en → is_Some en.2.2.1) ∧
       mrecv_ok (<[edual o := ((Sc', (x‾)⁺), (m''.1, m''))]> (hview Ξ2)) Ψout ∧ hrecv K2 j (edual o) Ψout Ξ2 Ξ2') ∧
      hcut (chans_of (fout Σ E1')) Ξ1' Ξ2' ∧
      hnext qc.1 (EvSync i j (SSend o w)) (hforget K (Ξ1 ∪ Ξ2)) (hforget (chans_of (fout Σ E1')) (Ξ1' ∪ Ξ2'))) as SN.
    { intros N Hcm. pose proof (hok1 N Hcm) as Hk1. pose proof (hok2 N Hcm) as Hk2.
      pose proof (cnt_elim _ _ _ Hcm Hcnt) as (Hso & Hnx & Hssd & Htsum & Hbnd & Hpairs).
      pose proof (cnt_elim _ _ _ Hcm L2a) as Hlow2. cbn beta in Hlow2.
      assert (t1 = i) as ->.
      { destruct Hnx as (? & ? & ? & ? & ? & ? & ? & ? & ? & Ea & _). rewrite LΞ1 in Ea.
        by injection Ea as -> _ _ _. }
      destruct fm as [aa ma].
      assert (t2 = j) as ->.
      { assert (waits q2 j (edual o)) as Wj by (exists f, (SRecv (edual o) w), f'; split_and!; [done|done|simpl; clear; set_solver]).
        destruct (hk_redex Hk2 j (edual o) Wj) as [en' Ej]; [left; by eapply elem_of_dom_2|]. rewrite LΞ2 in Ej. by injection Ej as ->. }
      destruct (msg_cut_sn T TUnit q1 q2 Ξ1 Ξ2 Ξ1' Ξ2a Ξ2' K (chans_of (fout Σ E1')) K2 qc.1 E2' i j o w
        S0 x aa ma m U Sc S0' a'' m'' m U' Sc' Ψv Ψr Ψout Θe Σe) as ((A1 & A2 & A3 & A4) & A5 & _ & A7).
      - exact Hk1.
      - exact Hk2.
      - exact (hcut0 N Hcm).
      - exact Hdis.
      - intros ->. apply (nd12 j); by eapply elem_of_dom_2.
      - intros o' he E' Ht. pose proof (thr2 N Hcm o' he E') as A. rewrite Ht in A.
        apply (nd12 i); [by eapply elem_of_dom_2|done].
      - intros o' he E' Ht. pose proof (thr1 N Hcm o' he E') as A. rewrite Ht in A. apply (nd12 j A). by eapply elem_of_dom_2.
      - exact cut_of.
      - clear -HC1. set_solver.
      - exact HCC.
      - intros k Hk A. destruct (ch2 k Hk) as [B|[B|B]]; clear -A B HCC HC1; set_solver.
      - intros k Hk A. destruct (ch1 k Hk) as [B|[B|B]]; clear -A B HCC HC2; set_solver.
      - exact HoK.
      - exact Hn2.
      - exact LΞ1.
      - exact U1.
      - exact LΞ2.
      - exact U2.
      - exact Edel.
      - exact HΨo.
      - exact HΘx.
      - rewrite E1. exact Hss.
      - rewrite Efc. exact EΣ1.
      - exact Hso.
      - exact Hnx.
      - exact Hssd.
      - exact Htsum.
      - exact Hbnd.
      - exact Hpairs.
      - exact Hlow2.
      - exact (E2a N Hcm).
      - intros k A. unfold E2' in A. rewrite dom_insert_L, elem_of_union, elem_of_singleton in A.
        destruct A as [->|A]; [done|exact (proj1 (hc_sub2 _ _ _ _ _ _ _ _ _ Hm k A))].
      - done.
      - exact HdjΨ.
      - change qc.1 with (q1.1 ∪ q2.1 ∪ K). clear -HoK. set_solver.
      - change qc.1 with (q1.1 ∪ q2.1 ∪ K). rewrite Hch, Efc. unfold K2. rewrite HΨo. fold Σv. clear. set_solver.
      - unfold Ξ2'. reflexivity.
      - split_and!; done. }
    assert (mproj Ψout = Σv ∪ Θe) as HΨo' by exact HΨo.
    (* the receiver's offer *)
    assert (∀ jj, ole (oadd jj (c_take κ)) n → Pm κ cm jj W1 Ξ2' TUnit q2') as P2.
    { intros jj Hjj. unfold q2'. rewrite <-HΨo'.
      assert (ole (oadd jj (c_give κ)) n) as Hjg.
      { eapply ole_trans; [|exact Hjj]. apply oadd_mono_r. apply c_give_take. }
      apply (AR jj Ψout Ξ2' _ Hjj HdjΨ).
      - rewrite HΨo'. split; [reflexivity|exact Hok].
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
    rewrite Eqc. exists (hforget (chans_of (fout Σ E1')) (Ξ1' ∪ Ξ2')). split.
    - destruct (cm_cases cm) as [Hcm|[N Hcm]].
      + rewrite Hcm. change (mproj (hifc (qconn q1' q2' (chans_of (fout Σ E1'))).1 (hforget (chans_of (fout Σ E1')) (Ξ1' ∪ Ξ2')))
          = mproj (hifc qc.1 (hforget K (Ξ1 ∪ Ξ2)))).
        rewrite (hc_iface_f _ _ _ _ _ _ _ _ _ Hc''), (hc_iface_f _ _ _ _ _ _ _ _ _ Hm). exact Hif.
      + rewrite Hcm. simpl. eexists; split; [|apply hrepoint_refl]. by destruct (SN N Hcm) as (_ & _ & ?).
    - exact (sync_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC (c_give κ) (c_take κ) Ξ1' q1' Ξ2' q2' _ _ _ _ ltac:(lia) ltac:(lia) AP A2 Hc'').
  Qed.

  Local Lemma cut_of2 o : o ∈ dom Ξ2 → edual o ∈ dom Ξ1 → ech o ∈ K.
  Proof. intros A B. rewrite <-ech_edual. apply cut_of; [done|by rewrite edual_edual]. Qed.

  (** A message across the cut, q2 sending on o and q1 receiving on o‾. *)
  Lemma tau_msg21 i j o w e e' f f' :
    q2.2 !! i = Some e → q1.2 !! j = Some f →
    tstep e (LSess (SSend o w)) e' → tstep f (LSess (SRecv (edual o) w)) f' →
    ∃ Ξ', htau cm W1 (EvSync i j (SSend o w)) qc (qc.1, <[j := f']> (<[i := e']> qc.2)) (hforget K (Ξ1 ∪ Ξ2)) Ξ' ∧
      mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (qc.1, <[j := f']> (<[i := e']> qc.2)).
  Proof.
    intros Hi Hj He Hf.
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    pose proof (conn_sym _ _ _ _ _ _ Hc) as Hcs. pose proof Hcs as [_ _ Hcuts _ _ _ _ _ _ _ _ _].
    pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & S2s & _)).
    pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & S1r & _)).
    assert (ech o ∉ q2.1 → istep q2 (EvOffer i (SSend o w)) (q2.1 ∖ sentc (SSend o w), <[i := e']> q2.2)) as St2.
    { intros N2. rewrite (surjective_pairing q2) at 1. eapply p_act_session; [exact Hi|exact He|simpl; clear -N2; set_solver]. }
    assert (ech o ∉ q1.1 → istep q1 (EvOffer j (SRecv (edual o) w)) (q1.1 ∖ sentc (SRecv (edual o) w), <[j := f']> q1.2)) as St1.
    { intros N1. rewrite (surjective_pairing q1) at 1. eapply p_act_session; [exact Hj|exact Hf|simpl; rewrite ech_edual; clear -N1; set_solver]. }
    assert (ech o ∉ q2.1) as Hn2.
    { intros Ho. destruct (S1r _ _ _ _ (St1 ltac:(clear -Ho HCC; set_solver))) as (S0 & x & fm & m & U & S & Hl & _).
      apply lk1, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, ech_edual in Hl. clear -Hl Ho HC2; set_solver. }
    assert (ech o ∉ q1.1) as Hn1.
    { intros Ho. destruct (S2s _ _ _ _ (St2 Hn2)) as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ' & Hl & _).
      apply lk2, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, HKD in Hl. clear -Hl Ho HC1; set_solver. }
    destruct (S2s _ _ _ _ (St2 Hn2)) as (S0 & x & fm & m & U & Sc & Ψv & Ψr & Θe & Σe & Ψout & Ξ2' &
      L2 & U1 & Dvr & Edel & HΘe & Hss & HΨo & EΣ2 & Hcnt & AV & AP).
    destruct (S1r _ _ _ _ (St1 Hn1)) as (S0' & x' & fm' & m' & U' & Sc' & L1 & U2 & HX7 & AR).
    pose proof (send_exact_hifc _ _ _ _ _ _ _ Edel HΨo HΘe) as HΘx.
    rewrite (sscope_set _ _ _ _ HΘx) in EΣ2, AP.
    simpl in EΣ2, AP, AR. rewrite ?difference_empty_L in AR. rewrite E1 in AR.
    pose proof (lk2 _ _ _ L2) as L2s. pose proof (lk1 _ _ _ L1) as L1s.
    assert (ech o ∈ K) as HoK.
    { apply elem_of_dom_2, elem_of_chans_of in L2s as A. apply elem_of_dom_2, elem_of_chans_of in L1s as B.
      rewrite chans_of_union in A, B. rewrite HKD in A. rewrite ech_edual in B. clear -A B H12 H1C H2C; set_solver. }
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
    { intros N Ecm. pose proof (hcut_sym _ _ _ (hcut0 N Ecm)) as Hc21.
      destruct (mpairi_live _ _ (Hc21 o _ _ HoK LΞ2 LΞ1)) as [_ Hp]; [simpl; by apply (idle_unfold_ne _ _ U1)|]. simpl in Hp.
      destruct (pdual_snd _ _ _ _ _ _ _ _ Hp U1 U2) as (_ & ? & ?). done. }
    rewrite (pt_dual_shift 1 x) in AR.
    set (Σv := mproj Ψv). set (Σr := mproj Ψr).
    assert (Σv ##ₘ Σr) as Dvr' by (by apply mdisj).
    assert (delete o (Σ2 ∪ ΣD) = Σv ∪ Σr) as Edel'.
    { unfold Σv, Σr. rewrite <-mproj_union, <-Edel, mproj_delete, E2. done. }
    rewrite E2 in Hss.
    assert (∀ o', o' ∈ dom Θe → ech o' ∈ q2.1) as HΘe' by (intros o' Ho'; by apply HΘe).
    pose proof (msg_ifc_matches Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o S0 x Lds Σv Σr Θe Σe Dvr' Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hok.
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
    set (K2 := ifc_closed E2' (mproj Ψout)).
    set (Ξ1' := hforget K2 (<[edual o := (j, ((Sc', (x⁺)‾), (fm'.2.1, fm'.2)))]> Ξ1a ∪ ((λ en : mentry, (j, en)) <$> Ψout))).
    assert (edual o ∈ dom Ξ1) as Hd1o by (by eapply elem_of_dom_2).
    assert (o ∈ dom Ξ2) as Hd2o by (by eapply elem_of_dom_2).
    assert (set_map ech (dom Ψout) ## q1.1) as HdjΨ.
    { rewrite <-dom_mproj, HΨo. exact Hdj. }
    assert (mproj (hifc (q1.1 ∪ ifc_closed E2' (mproj Ψout)) Ξ1') = recv_env E2' (mproj Ψout)) as Eenv1.
    { unfold Ξ1'. rewrite hifc_hforget by (unfold K2; clear; set_solver). unfold E2'. rewrite <-E1. rewrite <-(pt_dual_shift 1 x).
      apply (recv_env_held j (edual o) Ψout Ξ1 Ξ1a q1.1 Sc' (x‾) fm'.2); [done|done|done|by rewrite ech_edual|done|].
      rewrite E1, HΨo. rewrite (pt_dual_shift 1 x). exact Hok. }
    assert (dom Ψout = dom Σv ∪ dom Θe) as DΨo by (rewrite <-dom_mproj, HΨo; apply dom_union_L).
    assert (mchans (dom Ψout) = set_map ech (dom Σv ∪ dom Θe)) as Efc by (unfold mchans; by rewrite DΨo).
    assert (o ∉ dom Ψout) as NoΨ.
    { rewrite DΨo, elem_of_union. intros [A|A].
      - assert (o ∈ dom (delete o (Σ2 ∪ ΣD))) as B by (rewrite Edel', dom_union_L; clear -A; set_solver).
        rewrite dom_delete_L in B. clear -B; set_solver.
      - apply Hn2, HΘe', A. }
    rewrite ?Efc in EΣ2, AP. unfold mchans in EΣ2, AP. rewrite ?DΨo in EΣ2, AP.
    destruct fm' as [a'' m''].
    set (q2' := (q2.1 ∖ set_map ech (dom Σv ∪ dom Θe), <[i := e']> q2.2)).
    set (q1' := (q1.1 ∪ ifc_closed E2' (Σv ∪ Θe), <[j := f']> q1.2)).
    assert (∀ N, cm = Some N →
      (mwf Ψout ∧ (∀ o' en, Ψout !! o' = Some en → is_Some en.2.2.1) ∧
       mrecv_ok (<[edual o := ((Sc', (x‾)⁺), (m''.1, m''))]> (hview Ξ1)) Ψout ∧ hrecv K2 j (edual o) Ψout Ξ1 Ξ1') ∧
      hcut (chans_of (fout Σ E1')) Ξ2' Ξ1' ∧ (∀ k, k ∈ dom Ξ2' → k ∉ dom Ξ1') ∧
      hnext qc.1 (EvSync i j (SSend o w)) (hforget K (Ξ2 ∪ Ξ1)) (hforget (chans_of (fout Σ E1')) (Ξ2' ∪ Ξ1'))) as SN.
    { intros N Hcm. pose proof (hok1 N Hcm) as Hk1. pose proof (hok2 N Hcm) as Hk2.
      pose proof (cnt_elim _ _ _ Hcm Hcnt) as (Hso & Hnx & Hssd & Htsum & Hbnd & Hpairs).
      pose proof (cnt_elim _ _ _ Hcm L1a) as Hlow1. cbn beta in Hlow1.
      assert (t2 = i) as ->.
      { destruct Hnx as (? & ? & ? & ? & ? & ? & ? & ? & ? & Ea & _). rewrite LΞ2 in Ea.
        by injection Ea as -> _ _ _. }
      destruct fm as [aa ma].
      assert (t1 = j) as ->.
      { assert (waits q1 j (edual o)) as Wj by (exists f, (SRecv (edual o) w), f'; split_and!; [done|done|simpl; clear; set_solver]).
        destruct (hk_redex Hk1 j (edual o) Wj) as [en' Ej]; [left; by eapply elem_of_dom_2|]. rewrite LΞ1 in Ej. by injection Ej as ->. }
      apply (msg_cut_sn TUnit T q2 q1 Ξ2 Ξ1 Ξ2' Ξ1a Ξ1' K (chans_of (fout Σ E1')) K2 qc.1 E2' i j o w
        S0 x aa ma m U Sc S0' a'' m'' m U' Sc' Ψv Ψr Ψout Θe Σe).
      - exact Hk2.
      - exact Hk1.
      - exact (hcut_sym _ _ _ (hcut0 N Hcm)).
      - symmetry. exact Hdis.
      - intros ->. apply (nd12 j); by eapply elem_of_dom_2.
      - intros o' he E' Ht. pose proof (thr1 N Hcm o' he E') as A. rewrite Ht in A. apply (nd12 i A). by eapply elem_of_dom_2.
      - intros o' he E' Ht. pose proof (thr2 N Hcm o' he E') as A. rewrite Ht in A.
        apply (nd12 j); [by eapply elem_of_dom_2|done].
      - exact cut_of2.
      - clear -HC2. set_solver.
      - by symmetry.
      - intros k Hk A. destruct (ch1 k Hk) as [B|[B|B]]; clear -A B HCC HC2; set_solver.
      - intros k Hk A. destruct (ch2 k Hk) as [B|[B|B]]; clear -A B HCC HC1; set_solver.
      - exact HoK.
      - exact Hn1.
      - exact LΞ2.
      - exact U1.
      - exact LΞ1.
      - exact U2.
      - exact Edel.
      - exact HΨo.
      - exact HΘx.
      - rewrite E2. exact Hss.
      - rewrite Efc. exact EΣ2.
      - exact Hso.
      - exact Hnx.
      - exact Hssd.
      - exact Htsum.
      - exact Hbnd.
      - exact Hpairs.
      - exact Hlow1.
      - exact (E1a N Hcm).
      - intros k A. unfold E2' in A. rewrite dom_insert_L, elem_of_union, elem_of_singleton in A.
        destruct A as [->|A]; [done|exact (proj1 (hc_sub1 _ _ _ _ _ _ _ _ _ Hm k A))].
      - done.
      - exact HdjΨ.
      - change qc.1 with (q1.1 ∪ q2.1 ∪ K). clear -HoK. set_solver.
      - change qc.1 with (q1.1 ∪ q2.1 ∪ K). rewrite <-HKD. transitivity (q2.1 ∪ q1.1 ∪ chans_of ΣD); [clear; set_solver|].
        rewrite Hch, Efc. unfold K2. rewrite HΨo. fold Σv. clear. set_solver.
      - unfold Ξ1'. reflexivity. }
    assert (mproj Ψout = Σv ∪ Θe) as HΨo' by exact HΨo.
    (* the receiver's offer *)
    assert (∀ jj, ole (oadd jj (c_take κ)) n → Pm κ cm jj W1 Ξ1' T q1') as P1.
    { intros jj Hjj. unfold q1'. rewrite <-HΨo'.
      assert (ole (oadd jj (c_give κ)) n) as Hjg.
      { eapply ole_trans; [|exact Hjj]. apply oadd_mono_r. apply c_give_take. }
      apply (AR jj Ψout Ξ1' _ Hjj HdjΨ).
      - rewrite HΨo'. split; [reflexivity|exact Hok].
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
    rewrite Eqc. exists (hforget (chans_of (fout Σ (recv_env E2' (Σv ∪ Θe)))) (Ξ1' ∪ Ξ2')). split.
    - destruct (cm_cases cm) as [Hcm|[N Hcm]].
      + rewrite Hcm. change (mproj (hifc (qconn q1' q2' (chans_of (fout Σ (recv_env E2' (Σv ∪ Θe))))).1
          (hforget (chans_of (fout Σ (recv_env E2' (Σv ∪ Θe)))) (Ξ1' ∪ Ξ2'))) = mproj (hifc qc.1 (hforget K (Ξ1 ∪ Ξ2)))).
        rewrite (hc_iface_f _ _ _ _ _ _ _ _ _ Hc''), (hc_iface_f _ _ _ _ _ _ _ _ _ Hm).
        destruct Hc' as [_ _ _ _ _ _ D12 _ _ _ _ _].
        rewrite (map_union_comm (ConnectSplit.fin Σ (recv_env E2' (Σv ∪ Θe)))) by (apply chans_disj_map; by symmetry).
        rewrite Hif. unfold Σ. apply map_union_comm, chans_disj_map. by symmetry.
      + rewrite Hcm. simpl. eexists; split; [|apply hrepoint_refl]. destruct (SN N Hcm) as (_ & _ & _ & Hx). rewrite HK'.
        rewrite (map_union_comm Ξ1), (map_union_comm Ξ1'); [exact Hx| |].
        * apply map_disjoint_dom. exact (hc_disj _ _ _ _ _ _ _ _ _ Hc'').
        * apply map_disjoint_dom. exact Hdis.
    - exact (sync_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC (c_take κ) (c_give κ) Ξ1' q1' Ξ2' q2' _ _ _ _ ltac:(lia) ltac:(lia) A1 AP Hc'').
  Qed.
End cmsg.
