(** * P-Term at mode [Some N], the clauses of a single thread

    [core]: a single thread i in E over Θ, with the invariant [pth], has
    the clauses of P at mode [Some N] over [tag i Θ], given its spawns.
    P-Held from E's step obligations ([hok_one]), P-Ready's readiness over
    the held ends from E's readiness ([hready_one]), every update [hnext]
    from E's F-rules, and the continuation of P read above the environment
    of E by [Pm_cup] ([ac_EP]). *)

From GV Require Export compat.PTermLF.

(** ** Facts of single-thread steps *)

Lemma istep_one_offer C i e i' σ q' : istep (C, {[i := e]}) (EvOffer i' σ) q' →
  i' = i ∧ ∃ e', tstep e (LSess σ) e' ∧ subjs σ ## C ∧ q' = (C ∖ sentc σ, {[i := e']}).
Proof.
  intros Hst. destruct (istep_one _ _ _ _ _ Hst) as [(?&?&Heq&_)|[(?&?&Heq&_)|[(?&?&?&Heq&_)|
    [(?&?&?&Heq&_)|(σ' & e' & Heq & H1 & H2 & H3)]]]]; try discriminate.
  injection Heq as -> ->. eauto.
Qed.

Lemma mcap_insert (Θ : menv) o en : mcap Θ → is_Some en.2.1 → fle en.2.1 en.2.2.1 → is_Some en.2.2.1 →
  mcap (<[o := en]> Θ).
Proof. intros H A B D k e Hk. apply lookup_insert_Some in Hk as [[<- <-]|[_ Hk]]; [done|by apply (H k)]. Qed.

Lemma mcap_union (A B : menv) : mcap A → mcap B → mcap (A ∪ B).
Proof. intros HA HB o en Ho. apply lookup_union_Some_raw in Ho as [Ho|[_ Ho]]; [by apply (HA o)|by apply (HB o)]. Qed.

Lemma mcap_entry (Θ : menv) o en : mcap Θ → Θ !! o = Some en →
  is_Some en.2.2.1 ∧ fle en.2.2.1 en.2.2.1 ∧ is_Some en.2.2.1.
Proof.
  intros H Ho. destruct (H o en Ho) as (_ & _ & B). split_and!; [by apply B|apply fle_refl|done].
Qed.

(** The environment of E after a send against the held ends of P. *)
Lemma send_env_eq (Θ ΘM Θr : menv) o v i : ΘM ##ₘ Θr → delete o Θ = ΘM ∪ Θr →
  tag i (<[o := v]> (mtick Θr)) =
  <[o := (i, v)]> (filter (λ oe : cend * hentry, oe.1 ∉ dom ΘM) (tag i (mtick Θ))).
Proof.
  intros Hd HΘ. apply map_eq. intros k. rewrite tag_insert. destruct (decide (k = o)) as [->|Nk].
  { by rewrite !lookup_insert_eq. }
  rewrite !lookup_insert_ne by done. rewrite map_lookup_filter, !lookup_tag, !lookup_mtick.
  assert (Θ !! k = (ΘM ∪ Θr) !! k) as E by (by rewrite <-HΘ, lookup_delete_ne).
  rewrite E, lookup_union. destruct (ΘM !! k) as [eM|] eqn:EM; destruct (Θr !! k) as [er|] eqn:Er; simpl.
  - exfalso. by apply (map_disjoint_spec ΘM Θr) with k eM er in Hd.
  - assert (k ∈ dom ΘM) by (by eapply elem_of_dom_2). case_guard; simpl; first [done|exfalso; set_solver].
  - assert (k ∉ dom ΘM) by (by apply not_elem_of_dom). case_guard; simpl; first [done|exfalso; set_solver].
  - done.
Qed.

(** The held ends after a spawn: the ends M of the child go to j. *)
Lemma hown_split (ΘM Θr : menv) i j : ΘM ##ₘ Θr →
  hown (dom ΘM) j (tag i (ΘM ∪ Θr)) = tag i Θr ∪ tag j ΘM.
Proof.
  intros Hd. apply map_eq. intros k. unfold hown. rewrite map_lookup_imap, lookup_union, !lookup_tag, lookup_union.
  destruct (ΘM !! k) as [eM|] eqn:EM; destruct (Θr !! k) as [er|] eqn:Er; simpl.
  - exfalso. by apply (map_disjoint_spec ΘM Θr) with k eM er in Hd.
  - rewrite decide_True by (by eapply elem_of_dom_2). done.
  - rewrite decide_False by (by apply not_elem_of_dom). done.
  - done.
Qed.

(** ** The invariant along a receive *)

Section recv_inv.
  Context (Θ Ψin : menv) (C : gset chan) (o : cend) (v : mentry).
  Context (Hdp : mdp C Θ) (Hc : ech o ∉ C) (Ho : o ∈ dom Θ) (Hd : Θ ##ₘ Ψin).
  Context (HinC : ∀ k, k ∈ dom Ψin → ech k ∉ C).
  Context (Hok : mrecv_ok (<[o := v]> Θ) Ψin).

  Local Lemma rcv_entry k en : (<[o := v]> (mtick Θ) ∪ Ψin) !! k = Some en →
    ∃ en1, (<[o := v]> Θ ∪ Ψin) !! k = Some en1 ∧ en1.1 = en.1 ∧ en1.2.2 = en.2.2.
  Proof.
    rewrite !lookup_union. intros H. destruct (decide (k = o)) as [->|Nk].
    - rewrite lookup_insert_eq in H |- *. simpl in H |- *. destruct (Ψin !! o); simpl in H; injection H as <-; eauto.
    - rewrite lookup_insert_ne in H |- * by done. rewrite lookup_mtick in H.
      destruct (Θ !! k) as [e0|]; simpl in H |- *.
      + destruct (Ψin !! k); simpl in H; injection H as <-; eauto.
      + destruct (Ψin !! k); simpl in H; [injection H as <-; eauto|done].
  Qed.

  Local Lemma mpair_eqv en en' en1 en1' : en1.1 = en.1 → en1.2.2 = en.2.2 → en1'.1 = en'.1 → en1'.2.2 = en'.2.2 →
    mpairi en1 en1' → mpairi en en'.
  Proof. intros A B D E. apply mpairi_shape; congruence. Qed.

  Lemma rcv_mdp C2 : (∀ c, c ∈ C2 → c ∈ C ∨ ∃ k, k ∈ dom Ψin ∧ ech k = c) →
    mdp C2 (<[o := v]> (mtick Θ) ∪ Ψin).
  Proof.
    intros HC2 k en en' Hk E1 E2.
    destruct (rcv_entry _ _ E1) as (en1 & F1 & A1 & B1). destruct (rcv_entry _ _ E2) as (en2 & F2 & A2 & B2).
    apply (mpair_eqv _ _ en1 en2); [done..|].
    destruct (HC2 _ Hk) as [Hk'|(k' & Hk' & Ek)].
    - assert (Ψin !! k = None) as N1 by (apply not_elem_of_dom; intros Hx; by apply (HinC k)).
      assert (Ψin !! edual k = None) as N2 by (apply not_elem_of_dom; intros Hx; apply (HinC _ Hx); by rewrite ech_edual).
      assert (k ≠ o) as Nk by (intros ->; done).
      assert (edual k ≠ o) as Nk' by (intros E; apply Hc; by rewrite <-E, ech_edual).
      rewrite lookup_union, N1, lookup_insert_ne in F1 by done. rewrite lookup_union, N2, lookup_insert_ne in F2 by done.
      destruct (Θ !! k) eqn:K1; [|done]. destruct (Θ !! edual k) eqn:K2; [|done].
      simpl in F1, F2. injection F1 as <-. injection F2 as <-. by apply (Hdp k).
    - apply elem_of_dom in Hk' as [ei Hi].
      assert ((<[o := v]> Θ) !! k' = None) as Nk'.
      { apply not_elem_of_dom. rewrite dom_insert_L. assert (k' ∈ dom Ψin) by (by eapply elem_of_dom_2).
        pose proof Hd as Hd'. apply map_disjoint_dom in Hd'. set_solver. }
      assert ((<[o := v]> Θ ∪ Ψin) !! k' = Some ei) as Fi by (by rewrite lookup_union, Nk', Hi).
      destruct (ech_inj_dual k k' (eq_sym Ek)) as [-> | ->].
      + rewrite Fi in F1. injection F1 as <-. exact (Hok k' ei en2 Hi F2).
      + rewrite edual_edual, Fi in F2. injection F2 as <-. apply mpairi_sym. exact (Hok k' ei en1 Hi F1).
  Qed.
End recv_inv.

(** ** The held ends of a single thread over its restricted channels

    P reads thread i over Θ through [hforget C (tag i Θ)]: an idle
    restricted end is released, a live one is held without its protocol. *)

Lemma ftag_Some C i (Θ : menv) o t en : hforget C (tag i Θ) !! o = Some (t, en) →
  t = i ∧ ∃ en0, Θ !! o = Some en0 ∧ en.1.2 = en0.1.2 ∧ en.2 = en0.2 ∧
    ((ech o ∉ C ∧ en = en0) ∨ (ech o ∈ C ∧ ¬ idle en0.1.1 ∧ en.1.1 = sres)).
Proof.
  intros H. apply hforget_lookup_Some in H as (he & E & [[Hc Eh]|(Hc & Hi & Eh)]);
    apply lookup_tag_Some in E as (en0 & E & ->); simpl in *; injection Eh as -> ->.
  - split; [done|]. exists en0. split_and!; [done|done|done|left; by split].
  - split; [done|]. exists en0. split_and!; [done|done|done|right; by split_and!].
Qed.

Lemma ftag_live C i (Θ : menv) o en0 : Θ !! o = Some en0 → (ech o ∈ C → ¬ idle en0.1.1) →
  ∃ en, hforget C (tag i Θ) !! o = Some (i, en) ∧ en.1.2 = en0.1.2 ∧ en.2 = en0.2 ∧ (ech o ∉ C → en = en0).
Proof.
  intros E Hl. destruct (decide (ech o ∈ C)) as [Hc|Hc].
  - exists ((sres, en0.1.2), en0.2). split_and!; [|done|done|done].
    apply hforget_lookup_Some. exists (i, en0). split; [by rewrite lookup_tag, E|]. right. split_and!; [done|by apply Hl|done].
  - exists en0. split_and!; [|done..]. by rewrite hforget_lookup_ifc, lookup_tag, E.
Qed.

Lemma hpay_hforget K i X (Ξ : held) : hpay i X Ξ → hpay i X (hforget K Ξ).
Proof.
  intros H o en E Ho Hid. apply hforget_lookup_Some in E as ([t en0] & E & [[_ Eh]|(_ & Hi & Eh)]); simpl in *.
  - rewrite <-Eh in E. exact (H o en E Ho Hid).
  - injection Eh as Ei Ee. subst t. rewrite Ee. exact (H o en0 E Ho Hi).
Qed.

Lemma mrecv_ftag C i (Θ Ψin : menv) o v : (∀ k, k ∈ dom Ψin → ech k ∉ C) →
  mrecv_ok (<[o := v]> (hview (hforget C (tag i Θ)))) Ψin → mrecv_ok (<[o := v]> Θ) Ψin.
Proof.
  intros HC H k en en' E1 E2. apply (H k en en' E1). rewrite lookup_union in E2 |- *.
  destruct (decide (edual k = o)) as [Eo|Ne].
  { rewrite <-Eo in E2 |- *. rewrite lookup_insert_eq in E2. rewrite lookup_insert_eq. exact E2. }
  rewrite lookup_insert_ne in E2 by done. rewrite lookup_insert_ne by done.
  rewrite lookup_hview, hforget_lookup_ifc, lookup_tag by (rewrite ech_edual; apply HC; by eapply elem_of_dom_2).
  by destruct (Θ !! edual k).
Qed.

(** ** The clauses *)

(** A step of a kind other than a link acts on a live end. *)
Lemma skind_live σ S : skind σ S → ¬ slink σ → ¬ idle S.
Proof.
  intros Hk Hl Hi. unfold idle in Hi. destruct σ; simpl in Hk, Hl;
    [destruct Hk as (? & ? & ? & Hk)|destruct Hk as (? & ? & ? & Hk)|idtac|destruct Hk as (? & ? & Hk)|destruct Hk as (? & ? & Hk)|by apply Hl];
    congruence.
Qed.

Section lf.
  Context (κ : ctable).
  Local Abbreviation NN := (Some tt : mode).
  Local Abbreviation cm := (Some NN : option mode).

  Definition PTermLF (m : Ix) : Prop :=
    ∀ W Θ T t i C, tfree T → pth C Θ → Em κ cm m W Θ T ∅ None t →
      Pm κ cm m W (hforget C (tag i Θ)) T (C, {[i := t]}).

  (** The kind of a step of E against the protocol of its end. *)
  Lemma kind_one n W Θ T e σ e' o en : Em κ cm n W Θ T ∅ None e → tstep e (LSess σ) e' → o ∈ sends σ →
    Θ !! o = Some en → skind σ en.1.1.
  Proof.
    intros HE Hst Ho Hen. destruct (Em_step_desc κ cm n W W Θ T ∅ None e _ e' HE (wext_refl W) Hst) as (T' & _ & _ & Hob).
    destruct σ as [o' w|o' w|o'|o' b|o' b|os]; simpl in Hob, Ho |- *; [..|done];
      apply elem_of_singleton in Ho as ->.
    - destruct Hob as (S0 & x & fm & m & U & S & ΘM & Θr & L & Hu & _). rewrite L in Hen. injection Hen as <-. eauto.
    - destruct Hob as (S0 & x & fm & m & U & S & L & Hu & _). rewrite L in Hen. injection Hen as <-. eauto.
    - destruct Hob as (S0 & x & fm & L & Hu & _). rewrite L in Hen. injection Hen as <-. exact (close_ok_lf _ Hu).
    - destruct Hob as (S0 & x & fm & S1 & S2 & L & Hu & _). rewrite L in Hen. injection Hen as <-. eauto.
    - destruct Hob as (S0 & x & fm & S1 & S2 & L & Hu & _). rewrite L in Hen. injection Hen as <-. eauto.
  Qed.

  (** P-Held from E. *)
  Lemma hok_one n W Θ T e i C : tfree T → pth C Θ → Em κ cm n W Θ T ∅ None e →
    hok T (C, {[i := e]}) (hforget C (tag i Θ)).
  Proof.
    intros HT ((Σ & ΘB & Hs) & Hcap & Hdp) HE.
    assert (∀ o en en', ech o ∈ C → Θ !! o = Some en → Θ !! edual o = Some en' → ¬ idle en.1.1 → ¬ idle en'.1.1) as Hlv.
    { intros o en en' Hc E1 E2 Hl Hl'. destruct (Hdp o en en' Hc E1 E2) as [[_ P]|[I _]]; [|done].
      apply Hl, idle_dual_f, (idle_ssub _ _ P), Hl'. }
    assert (∀ o en, hview (hforget C (tag i Θ)) !! o = Some en → ∃ en0, Θ !! o = Some en0 ∧ en.2 = en0.2 ∧
              (ech o ∈ C → ¬ idle en0.1.1)) as Hv.
    { intros o en Ho. rewrite lookup_hview in Ho. destruct (hforget C (tag i Θ) !! o) as [[t en1]|] eqn:E; [|done].
      simpl in Ho. injection Ho as <-. destruct (ftag_Some _ _ _ _ _ _ E) as (_ & en0 & E0 & _ & F & H).
      exists en0. split_and!; [done|done|]. intros Hc. destruct H as [[A _]|(_ & B & _)]; done. }
    constructor.
    - done.
    - intros o t en Ho. destruct (ftag_Some _ _ _ _ _ _ Ho) as (-> & _). simpl. rewrite lookup_singleton_eq. by eexists.
    - intros o Hc Ho. apply elem_of_dom in Ho as [[t en] Ho]. destruct (ftag_Some _ _ _ _ _ _ Ho) as (-> & en0 & E0 & _ & _ & H).
      destruct H as [[A _]|(_ & Hl & _)]; [done|].
      destruct (sth_both _ _ _ _ o Hs Hc) as [_ B]. rewrite dom_mproj in B. apply elem_of_dom in B as [en1 E1].
      destruct (ftag_live C i Θ (edual o) en1 E1 (λ _, Hlv o en0 en1 Hc E0 E1 Hl)) as (en2 & H2 & _). by eapply elem_of_dom_2.
    - intros o t S x fm Hc H. exact (hforget_shape _ _ _ _ _ _ _ Hc H).
    - intros o t t' S x S' x' fm fm' Hc H1 H2.
      destruct (ftag_Some _ _ _ _ _ _ H1) as (_ & [[S1 x1] f1] & E1 & P1 & _). destruct (ftag_Some _ _ _ _ _ _ H2) as (_ & [[S2 x2] f2] & E2 & P2 & _).
      simpl in P1, P2. subst x x'.
      destruct (st_pairs _ _ _ _ Hs o Hc) as (S0 & x0 & S0' & B1 & B2 & _).
      apply (sth_lookup_B _ _ _ _ _ _ Hs) in B1, B2. rewrite lookup_mproj, E1 in B1. rewrite lookup_mproj, E2 in B2.
      simpl in B1, B2. injection B1 as -> ->. injection B2 as -> ->. done.
    - simpl. rewrite hifc_hforget by done. rewrite (iface_sth C i Θ Σ ΘB Hs). exact (st_free _ _ _ _ Hs).
    - intros o en Ho. destruct (Hv o en Ho) as (en0 & E0 & F & _). rewrite F. by apply Hcap in E0.
    - intros o en en' Hc H1 H2. destruct (Hv o en H1) as (en0 & E0 & F & L). destruct (Hv _ en' H2) as (en0' & E0' & F' & _).
      rewrite F, F'. exact (proj1 (mpairi_live _ _ (Hdp o _ _ Hc E0 E0') (L Hc))).
    - intros s o (e0 & σ & e' & Hs0 & Hst & Ho) Hor. simpl in Hs0. apply lookup_singleton_Some in Hs0 as [<- <-].
      assert (o ∈ dom Θ) as [en0 E0]%elem_of_dom by exact (Em_sends_any κ cm n W Θ T ∅ None e σ e' HE Hst o Ho).
      assert (ech o ∈ C → ¬ idle en0.1.1) as Hl.
      { intros Hc Hid. destruct Hor as [Hd|Hnl].
        - apply elem_of_dom in Hd as [[t en] Hd]. destruct (ftag_Some _ _ _ _ _ _ Hd) as (_ & en1 & E1 & _ & _ & [[A _]|(_ & B & _)]); [done|].
          rewrite E0 in E1. injection E1 as <-. done.
        - pose proof (kind_one n W Θ T e σ e' o en0 HE Hst Ho E0) as Hk.
          destruct σ as [o' w|o' w|o'|o' b|o' b|os]; try (exact (skind_live _ _ Hk (λ x, x) Hid)).
          apply Hnl. exists e, os, e'. split; [simpl; by rewrite lookup_singleton_eq|done]. }
      destruct (ftag_live C i Θ o en0 E0 Hl) as (en & H & _). by exists en.
    - intros s s' e0 e' f f' σ σ' o Hc Hs0 Hst Ho Hs1 Hst' Ho'. simpl in Hs0, Hs1.
      apply lookup_singleton_Some in Hs0 as [<- <-]. apply lookup_singleton_Some in Hs1 as [_ <-].
      assert (o ∈ dom Θ) as [en Eo]%elem_of_dom by exact (Em_sends_any κ cm n W Θ T ∅ None e σ e' HE Hst o Ho).
      assert (edual o ∈ dom Θ) as [en' Eo']%elem_of_dom by exact (Em_sends_any κ cm n W Θ T ∅ None e σ' f' HE Hst' _ Ho').
      pose proof (kind_one n W Θ T e σ e' o en HE Hst Ho Eo) as K1. pose proof (kind_one n W Θ T e σ' f' _ en' HE Hst' Ho' Eo') as K2.
      destruct (decide (idle en.1.1)) as [Id|Id].
      + destruct σ as [o' w|o' w|o'|o' b|o' b|os]; try (exfalso; exact (skind_live _ _ K1 (λ x, x) Id)). by destruct σ'.
      + apply (skind_fit σ σ' en.1.1 en'.1.1 K1 K2). exact (proj2 (mpairi_live _ _ (Hdp o _ _ Hc Eo Eo') Id)).
    - intros o t en Ho Hid. destruct (ftag_Some _ _ _ _ _ _ Ho) as (-> & en0 & Eo & _). simpl. rewrite lookup_singleton_eq.
      destruct (act e) as [a|] eqn:Ha.
      + destruct (act_offer _ _ (alabel a) Ha (offers_alabel a)) as [e' He']. eauto.
      + exfalso. apply irred_act in Ha. pose proof (Em_stop κ cm n W Θ T ∅ None e (tfree_plain _ HT) HE Ha) as Hvn.
        pose proof (Vm_tfree_nil κ cm _ _ _ _ _ HT Hvn) as H0. by rewrite H0 in Eo.
  Qed.

  (** P-Ready over the held ends from E's readiness. *)
  Lemma hready_one n W W1 Θ T e i C : Em κ cm n W Θ T ∅ None e →
    (¬ irred e → ready _ W1(mproj Θ ∣ ∅, e)) → hready W1 (C, {[i := e]}) (hforget C (tag i Θ)).
  Proof.
    intros HE Hrd s o (e0 & σ & e' & Hs0 & Hst & Ho) Hnl e1 en He1 Hne Hid.
    simpl in Hs0. apply lookup_singleton_Some in Hs0 as [<- <-].
    destruct (ftag_Some _ _ _ _ _ _ He1) as (_ & en1 & He1' & P1 & _ & Hen1).
    assert (¬ idle en1.1.1) as Hid1 by (destruct Hen1 as [[_ ->]|(_ & ? & _)]; done).
    assert (¬ link_t e) as Hl.
    { intros (os & e'' & Hl). apply Hnl. exists e, os, e''. split; [simpl; by rewrite lookup_singleton_eq|done]. }
    assert (¬ irred e) as Hni by (intros Hi; exact (Hi _ _ Hst)).
    destruct (Hrd Hni (sess_stable _ _ _ Hst)) as [_ [?|Hbr]]; [done|].
    assert (o ∈ dom Θ) as [[[S x] fm] Lo]%elem_of_dom by exact (Em_sends_any κ cm n W Θ T ∅ None e σ e' HE Hst o Ho).
    assert (offered_t (mproj Θ) e o) as Hot.
    { split; [rewrite dom_mproj; by eapply elem_of_dom_2|eauto]. }
    destruct (Hbr o S x Hot ltac:(by rewrite lookup_mproj, Lo)) as [B _].
    assert (¬ idle S) as HlS.
    { pose proof (kind_one n W Θ T e σ e' o _ HE Hst Ho Lo) as Hk.
      destruct σ as [o' w|o' w|o'|o' b|o' b|os]; try (exact (skind_live _ _ Hk (λ x, x))).
      exfalso. apply Hnl. exists e, os, e'. split; [simpl; by rewrite lookup_singleton_eq|done]. }
    destruct (ftag_live C i Θ o _ Lo (λ _, HlS)) as (en2 & Lf & Pt & _).
    unfold hpt. rewrite Lf. simpl. rewrite Pt, P1. simpl.
    apply (B e1 en1.1.1 en1.1.2); [rewrite lookup_mproj, He1'; by destruct en1 as [[? ?] ?]|].
    intros Hot'. apply Hne. symmetry. exact (offered_one _ _ _ _ Hot Hot' Hl).
  Qed.

  Section core.
    Context (n : Ix) (IH : ∀ j, olt j n → PTermLF j).
    Context (X : merel) (HXr : merel_ren X).
    Context (HX : ∀ W Θ T e i C, tfree T → pth C Θ → X W Θ T ∅ None e →
                   Pm κ cm n W (hforget C (tag i Θ)) T (C, {[i := e]})).

    (** A continuation of E gives the continuation of P at every held
        ends above the environment of E. *)
    Lemma ac_EP W Θ' T e i C' c Ξ' : tfree T → pth C' Θ' → hcup (hforget C' (tag i Θ')) Ξ' →
      mat_cost_E n c (Em κ cm) X W Θ' T ∅ None e →
      mat_cost_P n c (Pm κ cm) (Pm κ cm n) W Ξ' T (C', {[i := e]}).
    Proof.
      intros HT Hp Hc [A1 A2]. split.
      - intros Hc0. eapply Pm_cup; [exact Hc|]. exact (HX _ _ _ _ _ _ HT Hp (A1 Hc0)).
      - intros Hc0 j Hj. eapply Pm_cup; [exact Hc|].
        exact (IH j (oadd_lt _ _ _ Hc0 Hj) W Θ' T e i C' HT Hp (A2 Hc0 j Hj)).
    Qed.

    Lemma pth_tick C Θ : pth C Θ → pth C (mtick Θ).
    Proof.
      intros ((Σ & ΘB & Hs) & Hcap & Hdp). split_and!; [|by apply mcap_mtick|by apply mdp_mtick].
      exists Σ, ΘB. by rewrite mproj_mtick.
    Qed.
  End core.
End lf.
