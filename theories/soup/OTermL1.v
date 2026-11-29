(** * (L1) along the open runs of P-Term (P_LF v2, stage 3, item 4)

    [o_criterion] (soup/OCriterion.v) along an open run that carries the
    open soup at every position ([oinv]) and follows the events
    ([osuccK]). The dependency, the measure and the rank are those of
    soup/LFAdequacy.v: t waits for the holder of the dual end of its end
    in the ownership, the measure is the counter of that dual end, the
    rank is the point of t's end. [I k t] says that t waits on no
    interface end at k. Where it holds, the end of a pending thread is
    restricted, so its dual end is held, and the closed arguments go
    through. Offers of the holder tick the dual end, or hand it to the
    environment (then t waits on an interface end), or are free (a link
    offer). A mixed link that renames t's end puts t on an interface end. *)

From stdpp Require Import relations.
From GV Require Export soup.OCriterion.
From GV Require Import lockfree.Criterion.

(** ** Offers, without the soup *)

Lemma istep_offer_inv q i σ q' : istep q (EvOffer i σ) q' →
  ∃ e e', q.2 !! i = Some e ∧ tstep e (LSess σ) e' ∧ subjs σ ## q.1 ∧ q' = (q.1 ∖ sentc σ, <[i := e']> q.2).
Proof. destruct q as [C M]. intros H. inversion H; subst. simpl. eauto 10. Qed.

(** The ends an offer of thread i acts on or sends are held by i. *)
Definition offer_ends (K : own) (i : nat) (σ : slabel) : Prop :=
  (∀ o, o ∈ sends σ → owns K o i) ∧ (∀ o v, σ = SSend o v → ∀ m, m ∈ fends v → owns K m i ∧ m ≠ o).

Lemma koffer_keep K i σ Ψin o h : offer_ends K i σ → K !! o = Some h → h.(h_th) ≠ i →
  koffer i σ Ψin K !! o = Some h.
Proof.
  intros [Hs Hv] Ho Hi.
  assert (∀ o', owns K o' i → o ≠ o') as Hne.
  { intros o' (h' & Ho' & E') ->. rewrite Ho in Ho'. injection Ho' as <-. done. }
  assert (Htk : ∀ M, o ∉ M → ktick i i M K !! o = Some h).
  { intros M HM. unfold ktick. rewrite lookup_kmod, Ho. simpl. rewrite decide_False; [done|]. intros [[?|?] _]; done. }
  destruct σ as [o' w|o' w|o'|o' b|o' b|os]; simpl.
  - assert (o ≠ o') as H1 by (apply Hne, Hs; simpl; set_solver).
    unfold kact. rewrite lookup_insert_ne by done. unfold ktick. rewrite lookup_kmod.
    assert (o ∉ fends w) as H2 by (intros Hm; apply (Hne o); [exact (proj1 (Hv o' w eq_refl o Hm))|done]).
    assert (mrem (fends w) K !! o = Some h) as -> by (apply lookup_mrem_Some; done).
    simpl. rewrite decide_False; [done|]. intros [[?|?] _]; done.
  - apply lookup_union_Some_l. assert (o ≠ o') as H1 by (apply Hne, Hs; simpl; set_solver).
    unfold kact. rewrite lookup_insert_ne by done. by apply Htk.
  - assert (o ≠ o') as H1 by (apply Hne, Hs; simpl; set_solver).
    unfold ktick. rewrite lookup_kmod.
    assert (mrem {[o']} K !! o = Some h) as -> by (apply lookup_mrem_Some; set_solver).
    simpl. rewrite decide_False; [done|]. intros [[?|?] _]; done.
  - assert (o ≠ o') as H1 by (apply Hne, Hs; simpl; set_solver).
    unfold kact. rewrite lookup_insert_ne by done. by apply Htk.
  - assert (o ≠ o') as H1 by (apply Hne, Hs; simpl; set_solver).
    unfold kact. rewrite lookup_insert_ne by done. by apply Htk.
  - apply lookup_mrem_Some. split; [done|]. intros Hos. by apply (Hne o); [apply Hs|].
Qed.

Lemma ol_offer_ends N η n W Σ T a A U i e σ e' :
  olt ozero n → soup_invk N η n W Σ T a A U → (s_q a).2 !! i = Some e → tstep e (LSess σ) e' →
  offer_ends (s_K a) i σ.
Proof.
  intros Hn Hs Hi Hst. destruct (act_step _ _ _ Hst) as (a1 & Ha & Hoff). split.
  - intros o Ho. destruct σ as [o' w|o' w|o'|o' b|o' b|os].
    5: { apply offers_bra in Hoff as ->. simpl in Ho. apply elem_of_singleton in Ho as ->.
         exact (ol_held _ _ _ _ _ _ _ _ _ Hs i e _ o' Hi Ha eq_refl). }
    4: { apply offers_sel in Hoff as ->. simpl in Ho. apply elem_of_singleton in Ho as ->.
         exact (ol_held _ _ _ _ _ _ _ _ _ Hs i e _ o' Hi Ha eq_refl). }
    3: { apply offers_close in Hoff as ->. simpl in Ho. apply elem_of_singleton in Ho as ->.
         exact (ol_held _ _ _ _ _ _ _ _ _ Hs i e _ o' Hi Ha eq_refl). }
    2: { apply offers_recv in Hoff as ->. simpl in Ho. apply elem_of_singleton in Ho as ->.
         exact (ol_held _ _ _ _ _ _ _ _ _ Hs i e _ o' Hi Ha eq_refl). }
    1: { apply offers_send in Hoff as ->. simpl in Ho. apply elem_of_singleton in Ho as ->.
         exact (ol_held _ _ _ _ _ _ _ _ _ Hs i e _ o' Hi Ha eq_refl). }
    apply offers_link in Hoff as (o1 & o2 & -> & ->). simpl in Ho.
    destruct (ol_link_held _ _ _ _ _ _ _ _ _ Hs i e o1 o2 Hi Ha) as [H1 H2].
    apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_singleton in Ho as ->; done.
  - intros o v -> m Hm. pose proof (ol_obl _ _ _ _ _ _ _ _ _ Hs i e _ e' Hi Hst) as H1. cbn [MEobl] in H1.
    destruct H1 as (S0 & x & fm & m0 & U0 & S & ΨM & Ψr & Ho & _ & Hd & HΨ & _ & _ & HV & _).
    assert (HM : dom ΨM = fends v).
    { destruct (decide (c_give live = 0)) as [Hc|Hc].
      - rewrite <-(Vm_exact _ _ _ _ _ _ _ (proj1 HV Hc)). by rewrite dom_mtick.
      - rewrite <-(Vm_exact _ _ _ _ _ _ _ (proj2 HV Hc ozero Hn (or_intror eq_refl))). by rewrite dom_mtick. }
    rewrite <-HM in Hm. apply elem_of_dom in Hm as [v' Hv'].
    assert (delete o (kenv A (s_K a) i) !! m = Some v') as Hv'' by (rewrite HΨ; by apply lookup_union_Some_l).
    apply lookup_delete_Some in Hv'' as [Hne Hv''].
    split; [exact (owns_of_k _ _ _ _ _ Hv'')|done].
Qed.

Lemma tau_dom (EM : FairRun.excluded_middle) N C ev (Ψ Ψ' : menv) : ctau (Some N) C ev Ψ Ψ' → dom Ψ' = dom Ψ.
Proof.
  intros [[Hm1 Hm2] _]. destruct (EM (∃ o, mlinked C Ψ ev o)) as [[o Ho]|Hn].
  - destruct (Hm1 o Ho) as (en & en' & Hen & _ & ->). rewrite dom_insert_L. apply elem_of_dom_2 in Hen. set_solver.
  - rewrite Hm2; [done|]. intros o Ho. apply Hn. eauto.
Qed.

(** A session redex waits on its ends. *)
Lemma sess_waits q t e a : q.2 !! t = Some e → act e = Some a → is_sess a → ∃ o, waits q t o.
Proof.
  intros He Ha Hs. destruct (action_cases a) as [Had|(o & Ho)].
  - destruct a as [| | | |o|o w|o|o1 o2|o b|o]; try done; try (by destruct Hs).
    destruct (act_offer e (ALink o1 o2) (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [e' He'].
    exists o1, e, (SLink ({[o1]} ∪ {[o2]})), e'. split_and!; [done|done|simpl; set_solver].
  - destruct (aend_step e a o Ha Ho) as (σ & e' & Hst & Hσ). exists o, e, σ, e'. split_and!; [done|done|set_solver].
Qed.

Lemma rend_waits q t e a o : q.2 !! t = Some e → act e = Some a → aend a = Some o → waits q t o.
Proof.
  intros He Ha Ho. destruct (aend_step e a o Ha Ho) as (σ & e' & Hst & Hσ). exists e, σ, e'. split_and!; [done|done|set_solver].
Qed.

Lemma pend_cases' q t : pend q t →
  ∃ e a1, q.2 !! t = Some e ∧ act e = Some a1 ∧
    ((∃ o1 o2, a1 = ALink o1 o2) ∨ ∃ o, aend a1 = Some o ∧ rend q t = Some o).
Proof.
  intros (e & a1 & He & Ha & Hs). exists e, a1. split_and!; [done|done|].
  destruct a1; simpl in Hs; try (by destruct Hs); eauto.
  all: right; eexists; split; [done|]; unfold rend; by rewrite He; simpl; rewrite Ha.
Qed.

Lemma npend_end' q t : npend q t → ∃ e a1 o, q.2 !! t = Some e ∧ act e = Some a1 ∧ aend a1 = Some o ∧ rend q t = Some o.
Proof.
  intros [Hp Hna]. destruct (pend_cases' q t Hp) as (e & a1 & He & Ha & [(o1 & o2 & ->)|(o & Ho & Hr)]).
  - exfalso. apply Hna. by exists e, (ALink o1 o2).
  - eauto 10.
Qed.

Lemma rend_of' q t e a1 o : q.2 !! t = Some e → act e = Some a1 → aend a1 = Some o → rend q t = Some o.
Proof. intros He Ha Ho. unfold rend. by rewrite He; simpl; rewrite Ha. Qed.

Lemma rend_emap' q t g e a1 o : q.2 !! t = Some (emap g e) → act e = Some a1 → aend a1 = Some o →
  rend q t = Some (g o).
Proof. intros He Ha Ho. unfold rend. rewrite He. simpl. rewrite act_emap, Ha. simpl. by apply aend_amap. Qed.

Lemma kval_tick' (K K' : own) x h m h' :
  K !! x = Some h → h.(h_ctr) = Some m → 1 ≤ m → K' !! x = Some h' → h'.(h_ctr) = ftick h.(h_ctr) →
  kval K' x < kval K x.
Proof. intros Kh Hm H1 Kh' Hh'. unfold kval. rewrite Kh, Kh', Hh', Hm. simpl. lia. Qed.

Lemma fspare_one' Πs φs X x m c : fspare Πs φs X → x ∈ X → φs !! x = Some (Some m, c) → ¬ idle_at Πs x → 1 ≤ m.
Proof. intros H Hx Hφ Hi. pose proof (H x (Some m, c) Hx Hφ Hi) as Hle. simpl in Hle. lia. Qed.

Lemma compat_enabled'' q t s e es a1 a2 :
  t ≠ s → q.2 !! t = Some e → q.2 !! s = Some es → act e = Some a1 → act es = Some a2 → compat a1 a2 →
  (∀ o, a1 = AClose o → ech o ∈ q.1) → tenabled q t.
Proof. destruct q as [C M]. apply compat_enabled. Qed.

Lemma istep_new_C q i c q' : istep q (EvSolo i (LNew c) PickNone) q' → q'.1 = q.1 ∪ {[c]}.
Proof. destruct q as [C M]. intros H. inversion H; subst; [|done]. by destruct H7. Qed.

(** An offer on an end acts on its channel. *)
Lemma offer_subj a σ o : offers a (LSess σ) → aend a = Some o → ech o ∈ subjs σ.
Proof. intros Hoff Ho. pose proof (act_end_of' _ _ _ Ho Hoff) as Hae. destruct σ; simpl in Hae |- *; try done; injection Hae as ->; set_solver. Qed.

Lemma amap_id' a : amap id a = a.
Proof. destruct a; simpl; rewrite ?emap_id; done. Qed.

Lemma istep_link_C q u α o1 o2 q' : istep q (EvSolo u α (PickLink o1 o2)) q' → ech o1 ∈ q.1 ∧ q'.1 = q.1 ∖ {[ech o1]}.
Proof. destruct q as [C M]. intros H. inversion H; subst. simpl. done. Qed.

Section oterm.
  #[local] Set Default Proof Using "All".
  Context (EM : FairRun.excluded_middle).
  Context (N : nat) (T : ty) (R : world) (HRk : wranked R) (Ψ0 : menv) (p : proc) (ρ : orun).
  Context (Hρ : orun_of live (Some N) (λ _ _ _ _, True) R Ψ0 p ρ) (Hfair : ofair ρ).
  Context (sk : nat → lfstate) (Hq : ∀ k, s_q (sk k) = or_q ρ k).
  Context (Hinv : ∀ k, ∃ A U, oinv N T (or_Ψ ρ k) (or_W ρ k) (sk k) A U).
  Context (Hsucc : ∀ k, osuccK (sk k) (OpenRun.or_l ρ k) (s_K (sk (S k)))).

  Local Abbreviation r := (or_q ρ).
  Local Abbreviation l := (OpenRun.or_l ρ).
  Local Abbreviation Ψ := (or_Ψ ρ).
  Local Abbreviation Kk k := (s_K (sk k)).

  Lemma sk_soup k : ∃ A U, soup_invk N (ktop N) (onat 1) (or_W ρ k) (mproj (Ψ k)) T (sk k) A U.
  Proof. destruct (Hinv k) as (A & U & Hs & _). exists A, U. apply Hs. Qed.

  Lemma sk_stat k : ostat (Ψ k) (sk k).
  Proof. destruct (Hinv k) as (A & U & _ & _ & H). exact H. Qed.

  Lemma sk_W k : wext (or_W ρ k) (or_W ρ (S k)).
  Proof. apply Hρ. Qed.

  (** One position of the run with the ownership after it. *)
  Lemma ostep_cases k :
    (∃ ev tc, l k = Some ev ∧ itstep (r k) ev (r (S k)) ∧ ctau (Some (Some N)) (r k).1 ev (Ψ k) (Ψ (S k)) ∧
       Kk (S k) = own_next tc ev (Kk k)) ∨
    (∃ i σ q' Kc Ψin wW, l k = Some (EvOffer i σ) ∧ istep (r k) (EvOffer i σ) q' ∧ r (S k) = (q'.1 ∪ Kc, q'.2) ∧
       ooffer live (Some N) (r k).1 σ (Ψ k) (or_W ρ k) (Ψ (S k)) wW Kc ∧
       Kk (S k) = koffer i σ Ψin (Kk k)) ∨
    (l k = None ∧ r (S k) = r k ∧ Ψ (S k) = Ψ k ∧ Kk (S k) = Kk k).
  Proof.
    pose proof (Hsucc k) as Hs. destruct Hρ as (_ & _ & _ & _ & Hst).
    destruct (Hst k) as [(ev & wW & Hl & Hit & Hct & _)|[(i & σ & q' & Kc & wW & Hl & Hi & Hr & Ho & _)|(_ & Hr & Hl & HΨ & _)]].
    - left. rewrite Hl in Hs. destruct Hs as [(_ & tc & HK)|(i & σ & Ψin & -> & _)].
      + exists ev, tc. done.
      + destruct Hit as [_ Hτ]. by unfold ev_tau in Hτ.
    - right; left. rewrite Hl in Hs. destruct Hs as [(Hτ & _)|(i' & σ' & Ψin & Hev & HK)]; [by unfold ev_tau in Hτ|].
      injection Hev as <- <-. exists i, σ, q', Kc, Ψin, wW. split_and!; try done. by eapply ooffer_x_ooffer.
    - right; right. rewrite Hl in Hs. done.
  Qed.

  Lemma held_int k o t : owns (Kk k) o t → o ∉ dom (Ψ k) → ech o ∈ (r k).1.
  Proof.
    intros (h & Kh & _) Ho. destruct (sk_stat k) as (Hv & _). rewrite Hq in Hv.
    destruct (decide (ech o ∈ (r k).1)) as [?|Hc]; [done|]. exfalso. apply Ho.
    apply (proj1 (Hv o)). split; [by eapply elem_of_dom_2|done].
  Qed.

  (** t waits on no interface end at k. *)
  Definition I (k t : nat) : Prop := ∀ o, waits (r k) t o → o ∉ dom (Ψ k).

  Lemma held_at k t e a1 o : (r k).2 !! t = Some e → act e = Some a1 → aend a1 = Some o → owns (Kk k) o t.
  Proof.
    intros He Ha Ho. destruct (sk_soup k) as (A & U & Hs). rewrite <-(Hq k) in He.
    exact (ol_held _ _ _ _ _ _ _ _ _ Hs t e a1 o He Ha Ho).
  Qed.

  Lemma int_end k t e a1 o : (r k).2 !! t = Some e → act e = Some a1 → aend a1 = Some o → I k t → ech o ∈ (r k).1.
  Proof.
    intros He Ha Ho HI. apply (held_int k o t); [exact (held_at k t e a1 o He Ha Ho)|].
    apply HI. exact (rend_waits _ t e a1 o He Ha Ho).
  Qed.

  Definition wt (k t s : nat) : Prop :=
    pend (r k) t ∧ ∃ o, rend (r k) t = Some o ∧ owns (Kk k) (edual o) s.

  Definition fu (k t : nat) : nat :=
    match rend (r k) t with Some o => kval (Kk k) (edual o) | None => 0 end.

  Definition we (k t : nat) : point :=
    match rend (r k) t with Some o => kpt (Kk k) o | None => pvar 0 end.

  (** ** The easy clauses *)

  Lemma o_other k t e : t ∉ lparts (l k) → (r k).2 !! t = Some e → ∃ g, (r (S k)).2 !! t = Some (emap g e).
  Proof. exact (orun_other N _ R Ψ0 p ρ Hρ k t e). Qed.

  Lemma never_term k t e : (r k).2 !! t = Some e → (∀ j, k ≤ j → t ∉ lparts (l j)) →
    ∀ j, k ≤ j → ∃ g, (r j).2 !! t = Some (emap g e).
  Proof.
    intros He Hn j Hj. induction Hj as [|j Hj [g IH]]; [exists id; by rewrite emap_id|].
    destruct (o_other j t _ (Hn j ltac:(lia)) IH) as [g' Hg']. exists (g' ∘ g). by rewrite <-emap_emap.
  Qed.

  Lemma c_int (Hnst : ∀ t k, ¬ tstarve ρ t k) k t : (pend (r k) t ∨ admin_at (r k) t) → (∀ j, k ≤ j → t ∉ lparts (l j)) →
    ∃ j1, k ≤ j1 ∧ ∀ j, j1 ≤ j → I j t.
  Proof.
    intros Hpa Hn. assert (∃ e a, (r k).2 !! t = Some e ∧ act e = Some a) as (e & a & He & Ha).
    { destruct Hpa as [(e & a & ? & ? & _)|(e & a & ? & ? & _)]; eauto. }
    destruct (EM (is_sess a)) as [Hs|Hns].
    - apply (no_tstarve_internal EM ρ t k (Hnst t)). intros j Hj. split; [by apply Hn|].
      destruct (never_term k t e He Hn j Hj) as [g Hg].
      apply (sess_waits _ t (emap g e) (amap g a) Hg); [by rewrite act_emap, Ha|by apply amap_sess].
    - exists k. split; [done|]. intros j Hj o (e' & σ & e'' & He' & Hst & _).
      destruct (never_term k t e He Hn j Hj) as [g Hg]. rewrite Hg in He'. injection He' as <-.
      destruct (act_step _ _ _ Hst) as (a' & Ha' & Hoff). rewrite act_emap, Ha in Ha'. injection Ha' as <-.
      intros _. apply Hns. apply amap_sess with (g := g). unfold is_sess. rewrite (offers_asubjs _ _ Hoff). by eexists.
  Qed.

  Lemma c_adm k t : admin_at (r k) t → I k t → tenabled (r k) t.
  Proof.
    intros (e & a & He & Ha & Had) HI. apply (admin_enabled _ t e a He Ha Had).
    intros o1 o2 ->. left. destruct (sk_soup k) as (A & U & Hs). rewrite <-(Hq k) in He.
    destruct (ol_link_held _ _ _ _ _ _ _ _ _ Hs t e o1 o2 He Ha) as [H1 _]. rewrite <-(Hq k).
    rewrite (Hq k) in He. rewrite (Hq k). apply (held_int k o1 t H1). apply HI.
    destruct (act_offer e (ALink o1 o2) (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [e' He'].
    exists e, (SLink ({[o1]} ∪ {[o2]})), e'. split_and!; [done|done|simpl; set_solver].
  Qed.

  Lemma c_has k t : npend (r k) t → I k t → ∃ s, wt k t s.
  Proof.
    intros Hp HI. destruct (npend_end' _ _ Hp) as (e & a1 & o & He & Ha & Ho & Hr).
    pose proof (int_end k t e a1 o He Ha Ho HI) as Hc.
    destruct (sk_soup k) as (A & U & Hs). rewrite <-(Hq k) in He, Hc.
    destruct (ol_partner _ _ _ _ _ _ _ _ _ Hs t e a1 o He Ha Ho Hc) as (s & es & h' & Kh' & Eh' & _).
    exists s. split; [exact (proj1 Hp)|]. exists o. split; [done|by exists h'].
  Qed.

  Lemma c_hact k t s : npend (r k) t → I k t → wt k t s → ∃ es a, (r k).2 !! s = Some es ∧ act es = Some a.
  Proof.
    intros _ _ (_ & o & _ & h' & Kh' & Eh'). destruct (sk_soup k) as (A & U & Hs).
    destruct (os_owner _ _ _ _ _ _ _ _ _ Hs _ _ Kh') as [es Hes]. rewrite Eh' in Hes.
    destruct (ol_holder_act _ _ _ _ _ _ _ _ _ Hs s es _ h' Kh' Eh' Hes) as [a2 Ha2].
    rewrite (Hq k) in Hes. eauto.
  Qed.

  Lemma c_uniq k t s s' : npend (r k) t → wt k t s → wt k t s' → s = s'.
  Proof.
    intros _ (_ & o & Ho & H1) (_ & o' & Ho' & H2). rewrite Ho in Ho'. injection Ho' as <-.
    exact (owns_unique _ _ _ _ H1 H2).
  Qed.

  Lemma c_acc k s es : (r k).2 !! s = Some es → Acc tRs (cerase es).
  Proof.
    intros Hes. destruct (sk_soup k) as (A & U & Hs). rewrite <-(Hq k) in Hes.
    exact (Em_tacc _ _ _ _ _ _ _ _ (ol_E _ _ _ _ _ _ _ _ _ Hs s es Hes)).
  Qed.

  (** A free redex that takes part steps by a free label. *)
  Lemma c_free k s es a : s ∈ lparts (l k) → (r k).2 !! s = Some es → act es = Some a → is_free a →
    ∃ α e2 g, free_lbl α ∧ tstep es α e2 ∧ (r (S k)).2 !! s = Some (emap g e2).
  Proof.
    intros Hs Hes Ha Hf.
    destruct (ostep_cases k) as [(ev & tc & Hl & Hit & _)|[(i & σ & q' & Kc & Ψin & wW & Hl & Hi & Hr & _)|(Hl & _)]].
    - rewrite Hl in Hs. destruct (admin_step _ _ _ s es a Hit Hs Hes Ha (free_admin a Hf)) as (α & e' & g & _ & Hst & Hg).
      exists α, e', g. split_and!; [|done|done].
      destruct (act_step _ _ _ Hst) as (a' & Ha' & Ho). rewrite Ha in Ha'. injection Ha' as <-.
      by apply (offers_free a).
    - rewrite Hl in Hs. simpl in Hs. apply elem_of_singleton in Hs as ->.
      destruct (istep_offer_inv _ _ _ _ Hi) as (e & e' & He & Hst & _ & ->). rewrite Hes in He. injection He as <-.
      exists (LSess σ), e', id. split_and!; [|done|].
      + destruct (act_step _ _ _ Hst) as (a' & Ha' & Ho). rewrite Ha in Ha'. injection Ha' as <-.
        by apply (offers_free a).
      + rewrite Hr. simpl. rewrite emap_id. by rewrite lookup_insert_eq.
    - rewrite Hl in Hs. simpl in Hs. set_solver.
  Qed.
  Lemma offer_term k i σ q' Kc t e : r (S k) = (q'.1 ∪ Kc, q'.2) → istep (r k) (EvOffer i σ) q' → t ≠ i →
    (r k).2 !! t = Some e → (r (S k)).2 !! t = Some e.
  Proof.
    intros Hr Hi Hti He. destruct (istep_offer_inv _ _ _ _ Hi) as (ei & ei' & _ & _ & _ & ->).
    rewrite Hr. simpl. by rewrite lookup_insert_ne by done.
  Qed.

  Lemma sk_offer_ends k i e σ e' : (r k).2 !! i = Some e → tstep e (LSess σ) e' → offer_ends (Kk k) i σ.
  Proof.
    intros Hi Hst. destruct (sk_soup k) as (A & U & Hs). rewrite <-(Hq k) in Hi.
    exact (ol_offer_ends N (ktop N) (onat 1) (or_W ρ k) (mproj (Ψ k)) T (sk k) A U i e σ e' (onat_lt 0 1 ltac:(lia)) Hs Hi Hst).
  Qed.

  Lemma tau_ev_ends k ev : itstep (r k) ev (r (S k)) → ctau (Some (Some N)) (r k).1 ev (Ψ k) (Ψ (S k)) →
    ev_ends (Kk k) ev.
  Proof.
    intros [Hit Hτ] Hct. destruct (sk_soup k) as (A & U & Hs). pose proof (Hq k) as Hqk.
    destruct (sk k) as [[C Mq] K Ws] eqn:Ea. simpl in Hqk |- *. rewrite <-Hqk in Hit.
    apply (ol_ev_ends N (ktop N) (onat 1) (or_W ρ k) (mproj (Ψ k)) T C Mq K Ws A U ev (r (S k)) (onat_lt 0 1 ltac:(lia)) Hs Hit Hτ).
    intros i c ->. pose proof (istep_new_C _ _ _ _ Hit) as HC. simpl in HC.
    destruct (sk_stat (S k)) as (_ & _ & _ & HΣC & _). rewrite (Hq (S k)), HC in HΣC.
    unfold chans_of in *. rewrite !dom_mproj in HΣC |- *. rewrite (tau_dom EM _ _ _ _ _ Hct) in HΣC.
    intros Hx. apply (HΣC c Hx). set_solver.
  Qed.

  (** ** The rank is stable *)

  Lemma c_stab k t : npend (r k) t → t ∉ lparts (l k) → we (S k) t = we k t.
  Proof.
    intros Hp Ht. destruct (npend_end' _ _ Hp) as (e & a1 & o & He & Ha & Ho & Hr).
    unfold we. rewrite Hr. destruct (held_at k t e a1 o He Ha Ho) as (h & Kh & Eh).
    destruct (ostep_cases k) as [(ev & tc & Hl & Hst & Hct & HK)|[(i & σ & q' & Kc & Ψin & wW & Hl & Hi & Hr' & _ & HK)|(Hl & Hr' & _ & HK)]].
    - rewrite Hl in Ht. simpl in Ht. pose proof (tau_ev_ends k ev Hst Hct) as Hen.
      destruct ev as [u α [|j|o1 o2]|i j σ|i σ];
        try (rewrite (rend_emap' _ t id e a1 o); [|rewrite emap_id; apply (istep_other_eq _ _ _ t e (proj1 Hst));
          [done|intros ?????; discriminate|done]|done|done]; cbn [id];
          unfold kpt; rewrite HK, (own_next_keep tc _ (Kk k) t o h); [by rewrite Kh|done|intros ?????; discriminate|done|done|done]).
      simpl in Ht. assert (t ≠ u) as Htu by set_solver.
      rewrite (rend_emap' _ t (csub o1 o2) e a1 o); [|exact (istep_link_other _ _ _ _ _ _ t e (proj1 Hst) Htu He)|done|done].
      simpl in Hen. destruct Hen as (H1 & H2 & _).
      assert (o ≠ o1) by (eapply owns_ne; [exact Kh|exact Eh|exact H1|done]).
      assert (o ≠ o2) by (eapply owns_ne; [exact Kh|exact Eh|exact H2|done]).
      unfold kpt. rewrite HK. cbn [own_next]. change (delete o1 (delete o2 (Kk k))) with (kdel2 o1 o2 (Kk k)).
      rewrite (kmapr_lookup _ _ o h); [by rewrite Kh|apply kinj_csub|]. by apply lookup_kdel2.
    - rewrite Hl in Ht. simpl in Ht. assert (t ≠ i) as Hti by set_solver.
      destruct (istep_offer_inv _ _ _ _ Hi) as (ei & ei' & Hei & Hsti & _ & _).
      rewrite (rend_of' _ t e a1 o); [|exact (offer_term k i σ q' Kc t e Hr' Hi Hti He)|done|done].
      unfold kpt. rewrite HK, (koffer_keep _ i σ Ψin o h); [by rewrite Kh|exact (sk_offer_ends k i ei σ ei' Hei Hsti)|done|by rewrite Eh].
    - rewrite Hr', HK, Hr. done.
  Qed.

  (** ** The rank falls along a dependency *)

  Lemma c_rank k t s : npend (r k) t → I k t → wt k t s → npend (r k) s →
    tenabled (r k) t ∨ wchain_lt (or_W ρ) (we k s) (we k t).
  Proof.
    intros Hpt HI (_ & o & Ho & Hown) Hps.
    destruct (npend_end' _ _ Hpt) as (e & a1 & o' & He & Ha & Ho1 & Hr). rewrite Ho in Hr. injection Hr as <-.
    destruct (npend_end' _ _ Hps) as (es & a2 & o2 & Hes & Ha2 & Ho2 & Hr2).
    pose proof (int_end k t e a1 o He Ha Ho1 HI) as Hc.
    destruct (sk_soup k) as (A & U & Hs).
    unfold we. rewrite Ho, Hr2. rewrite <-(Hq k) in He, Hes, Hc.
    destruct (decide (o2 = edual o)) as [->|Hne].
    - left. rewrite <-(Hq k).
      assert (t ≠ s) as Hts.
      { intros <-. rewrite He in Hes. injection Hes as <-. rewrite Ha in Ha2. injection Ha2 as <-.
        rewrite Ho1 in Ho2. injection Ho2 as Hx. by apply (edual_ne o). }
      apply (compat_enabled'' _ t s e es a1 a2); try done.
      + exact (ol_compat _ _ _ _ _ _ _ _ _ Hs t e a1 o s es a2 He Ha Ho1 Hc Hes Ha2 Ho2).
      + intros o' ->. simpl in Ho1. by injection Ho1 as ->.
    - right. exists k. exact (ol_rank _ _ _ _ _ _ _ _ _ Hs t e a1 o s es a2 o2 He Ha Ho1 Hc Hown Hes Ha2 Ho2 Hne).
  Qed.

  (** ** An enabled pending thread stays enabled *)

  Lemma c_pers k t : npend (r k) t → I k t → I (S k) t → tenabled (r k) t → t ∉ lparts (l k) → tenabled (r (S k)) t.
  Proof.
    intros Hp HI HI' Hen Ht. destruct (npend_end' _ _ Hp) as (e & a1 & o & He & Ha & Ho & Hr).
    pose proof (int_end k t e a1 o He Ha Ho HI) as Hc.
    assert (Hcl : ∀ g, (r (S k)).2 !! t = Some (emap g e) → ∀ o'', amap g a1 = AClose o'' → ech o'' ∈ (r (S k)).1).
    { intros g Hg o'' Hcl. apply (int_end (S k) t (emap g e) (amap g a1) o''); [done|by rewrite act_emap, Ha| |done].
      pose proof (aend_amap g a1 o Ho) as Hx. rewrite Hcl in Hx |- *. done. }
    pose proof Hen as Hen0. destruct Hen as (ev0 & q0 & [Hst0 Hτ0] & Ht0).
    destruct (ev_partner _ _ _ t e a1 o Hst0 Hτ0 Ht0 He Ha Ho) as (s & es & a2 & _ & Hst' & Hes & Ha2 & Ho2 & Hcp).
    destruct (ostep_cases k) as [(ev & tc & Hl & Hst & Hct & HK)|[(i & σ & q' & Kc & Ψin & wW & Hl & Hi & Hr' & _ & HK)|(Hl & Hr' & _ & HK)]].
    - rewrite Hl in Ht. simpl in Ht.
      assert (Hs : s ∉ ev_parts ev).
      { intros Hsin. destruct (ev_partner _ _ _ s es a2 (edual o) (proj1 Hst) (proj2 Hst) Hsin Hes Ha2 Ho2)
          as (p0 & ep & a3 & Hpin & _ & Hep & Ha3 & Ho3 & _). rewrite edual_edual in Ho3.
        pose proof (held_at k p0 ep a3 o Hep Ha3 Ho3) as Hp'. pose proof (held_at k t e a1 o He Ha Ho) as Ht'.
        rewrite <-(owns_unique _ _ _ _ Ht' Hp') in Hpin. done. }
      destruct ev as [u α [|j|o1 o2]|i j σ|i σ];
        try (apply (compat_enabled'' _ t s e es a1 a2); [done|exact (istep_other_eq _ _ _ t e (proj1 Hst) Ht ltac:(intros ?????; discriminate) He)
          |exact (istep_other_eq _ _ _ s es (proj1 Hst) Hs ltac:(intros ?????; discriminate) Hes)|done|done|done|];
          intros o'' Hc''; apply (Hcl id); [rewrite emap_id; exact (istep_other_eq _ _ _ t e (proj1 Hst) Ht ltac:(intros ?????; discriminate) He)|by rewrite amap_id']).
      simpl in Ht, Hs. assert (t ≠ u) as Htu by set_solver. assert (s ≠ u) as Hsu by set_solver.
      pose proof (tau_ev_ends k _ Hst Hct) as Hen. simpl in Hen. destruct Hen as (H1 & H2 & _).
      destruct (held_at k t e a1 o He Ha Ho) as (h & Kh & Eh).
      destruct (held_at k s es a2 (edual o) Hes Ha2 Ho2) as (h' & Kh' & Eh').
      assert (o ≠ o1) by (eapply owns_ne; [exact Kh|exact Eh|exact H1|done]).
      assert (edual o ≠ o1) by (eapply owns_ne; [exact Kh'|exact Eh'|exact H1|done]).
      assert (Hgo : csub o1 o2 o = o).
      { apply csub_eq_off; [|done]. intros Hx. apply H0. by rewrite Hx, edual_edual. }
      assert (Hgo' : csub o1 o2 (edual o) = edual o).
      { apply csub_eq_off; [|done]. intros Hx. apply H. by apply edual_inj. }
      pose proof (istep_link_other _ _ _ _ _ _ t e (proj1 Hst) Htu He) as He'.
      pose proof (istep_link_other _ _ _ _ _ _ s es (proj1 Hst) Hsu Hes) as Hes'.
      apply (compat_enabled'' _ t s _ _ (amap (csub o1 o2) a1) (amap (csub o1 o2) a2) (not_eq_sym Hst') He' Hes').
      + by rewrite act_emap, Ha.
      + by rewrite act_emap, Ha2.
      + exact (compat_amap _ _ _ _ Hcp Ho Hgo Hgo').
      + exact (Hcl _ He').
    - rewrite Hl in Ht. simpl in Ht. assert (t ≠ i) as Hti by set_solver.
      assert (s ≠ i) as Hsi.
      { intros ->. destruct (istep_offer_inv _ _ _ _ Hi) as (ei & ei' & Hei & Hsti & Hsub & _).
        rewrite Hes in Hei. injection Hei as <-. destruct (act_step _ _ _ Hsti) as (a' & Ha' & Hoff).
        rewrite Ha2 in Ha'. injection Ha' as <-. pose proof (offer_subj _ _ _ Hoff Ho2) as Hx.
        rewrite ech_edual in Hx. exact (Hsub (ech o) Hx Hc). }
      apply (compat_enabled'' _ t s e es a1 a2); [done|exact (offer_term k i σ q' Kc t e Hr' Hi Hti He)
        |exact (offer_term k i σ q' Kc s es Hr' Hi Hsi Hes)|done|done|done|].
      intros o'' Hc''. apply (Hcl id); [rewrite emap_id; exact (offer_term k i σ q' Kc t e Hr' Hi Hti He)|by rewrite amap_id'].
    - rewrite Hr'. exact Hen0.
  Qed.



  (** ** The measure *)

  Definition ostay (k t : nat) : Prop :=
    fu (S k) t = fu k t ∧ (∀ s, wt k t s → s ∉ lparts (l k) → wt (S k) t s) ∧
    ∀ s, wt k t s → s ∈ lparts (l k) → free_at (r k) s ∧
      ∀ s', wt (S k) t s' → s' = s ∨
        ∃ es es', (r k).2 !! s = Some es ∧ (r (S k)).2 !! s' = Some es' ∧ tRs (cerase es') (cerase es).

  (** A thread whose end is an interface end at S k waits on it there. *)
  Lemma int_next k t e o h : (r (S k)).2 !! t = Some e → (∃ a1, act e = Some a1 ∧ aend a1 = Some o) →
    Kk (S k) !! o = Some h → ech o ∉ (r (S k)).1 → ¬ I (S k) t.
  Proof.
    intros He (a1 & Ha & Ho) Kh Hc HI. apply (HI o (rend_waits _ t e a1 o He Ha Ho)).
    destruct (sk_stat (S k)) as (Hv & _). rewrite Hq in Hv. apply (proj1 (Hv o)). split; [by eapply elem_of_dom_2|done].
  Qed.

  Lemma c_fuel k t : npend (r k) t → I k t → I (S k) t → t ∉ lparts (l k) → fu (S k) t < fu k t ∨ ostay k t.
  Proof.
    intros Hp HI HI' Ht.
    assert (Hconv : (fu (S k) t = fu k t ∧ (∀ s, wt (S k) t s ↔ wt k t s) ∧
       ∀ s, wt k t s → s ∈ lparts (l k) → free_at (r k) s) → ostay k t).
    { intros (Hf & Hw & Had). split_and!; [done|intros s Hs _; by apply Hw|].
      intros s Hs Hin. split; [by apply Had|]. intros s' Hs'. left. apply Hw in Hs'.
      exact (c_uniq k t s' s Hp Hs' Hs). }
    destruct (npend_end' _ _ Hp) as (e & a1 & o & He & Ha & Ho & Hr).
    pose proof (int_end k t e a1 o He Ha Ho HI) as Hci.
    destruct (held_at k t e a1 o He Ha Ho) as (ht & Kht & Eht).
    destruct (sk_soup k) as (A & U & Hs).
    pose proof He as He0. rewrite <-(Hq k) in He0. pose proof Hci as Hc0. rewrite <-(Hq k) in Hc0.
    destruct (ol_partner _ _ _ _ _ _ _ _ _ Hs t e a1 o He0 Ha Ho Hc0) as (s & es & h' & Kh' & Eh' & Hes0 & Hst').
    pose proof Hes0 as Hes. rewrite (Hq k) in Hes.
    pose proof (ol_busy _ _ _ _ _ _ _ _ _ Hs t e a1 o He0 Ha Ho Hc0 s (ex_intro _ h' (conj Kh' Eh'))) as Hbusy.
    destruct (sp_fin _ _ _ _ _ _ _ _ Hs (edual o) h' Kh') as [m Hm].
    assert (Hφs : ctrs (Kk k) s !! edual o = Some (Some m, h'.(h_cap))).
    { apply lookup_ctrs. exists h'. split_and!; [done|done|]. unfold hctr. by rewrite Hm. }
    assert (Hright : rend (r (S k)) t = Some o → Kk (S k) !! edual o = Some h' → (s ∈ lparts (l k) → free_at (r k) s) →
       fu (S k) t = fu k t ∧ (∀ s0, wt (S k) t s0 ↔ wt k t s0) ∧
       ∀ s0, wt k t s0 → s0 ∈ lparts (l k) → free_at (r k) s0).
    { intros Hr' HK' Had. unfold fu, wt. rewrite Hr', Hr. unfold kval. rewrite HK', Kh'.
      split_and!; [done| |].
      - intros s0. split.
        + intros (_ & o0 & Ho0 & Hown). injection Ho0 as <-. split; [exact (proj1 Hp)|]. exists o.
          split; [done|]. destruct Hown as (h0 & Kh0 & E0). rewrite HK' in Kh0. injection Kh0 as <-. by exists h'.
        + intros (_ & o0 & Ho0 & Hown). injection Ho0 as <-.
          split; [apply (orun_pend N _ R Ψ0 p ρ Hρ); [done|exact (proj1 Hp)]|].
          exists o. split; [done|]. destruct Hown as (h0 & Kh0 & E0). exists h0. rewrite HK'.
          rewrite Kh' in Kh0. by injection Kh0 as <-.
      - intros s0 (_ & o0 & Ho0 & Hown) Hsin. injection Ho0 as <-.
        rewrite (owns_unique _ _ _ _ Hown (ex_intro _ h' (conj Kh' Eh'))) in Hsin |- *. by apply Had. }
    assert (Hdrop : rend (r (S k)) t = Some o → kval (Kk (S k)) (edual o) < kval (Kk k) (edual o) → fu (S k) t < fu k t).
    { intros Hr' Hlt. unfold fu. rewrite Hr', Hr. exact Hlt. }
    destruct (ostep_cases k) as [(ev & tc & Hl & Hst & Hct & HK)|[(i & σ & q' & Kc & Ψin & wW & Hl & Hi & Hr' & Hoo & HK)|(Hl & Hr' & _ & HK)]].
    3: { right. apply Hconv. unfold fu, wt. rewrite Hr', HK.
         split_and!; [done|done|]. intros s0 _ Hs0. rewrite Hl in Hs0. simpl in Hs0. set_solver. }
    2: { (* an offer of thread i *)
      rewrite Hl in Ht. simpl in Ht. assert (t ≠ i) as Hti by set_solver.
      assert (rend (r (S k)) t = Some o) as Hr1 by (apply (rend_of' _ t e a1 o); [exact (offer_term k i σ q' Kc t e Hr' Hi Hti He)|done|done]).
      destruct (istep_offer_inv _ _ _ _ Hi) as (ei & ei' & Hei & Hsti & Hsub & Hq').
      pose proof (sk_offer_ends k i ei σ ei' Hei Hsti) as Hoe.
      destruct (decide (s = i)) as [->|Hsi].
      2: { right. apply Hconv, Hright; [done| |].
           - rewrite HK. apply koffer_keep; [done|done|by rewrite Eh'].
           - intros Hx. rewrite Hl in Hx. simpl in Hx. set_solver. }
      rewrite Hes in Hei. injection Hei as <-.
      destruct (act_step _ _ _ Hsti) as (a2 & Ha2 & Hoff).
      assert (edual o ∉ sends σ) as Hns.
      { intros Hx. apply (Hsub (ech o)); [|done]. destruct σ; simpl in Hx |- *; try (apply elem_of_singleton in Hx as <-; rewrite ech_edual; set_solver).
        apply elem_of_map. exists (edual o). split; [by rewrite ech_edual|done]. }
      assert (Htick : ∀ o', act_end σ = Some o' → 1 ≤ m).
      { intros o' Hae. pose proof (ol_act _ _ _ _ _ _ _ _ _ Hs i es σ ei' o' Hes0 Hsti Hae) as (_ & _ & Htk & _).
        assert (edual o ≠ o') as Hne.
        { intros Heq. subst o'. apply Hns. destruct σ; simpl in Hae |- *; try done; injection Hae as ->; set_solver. }
        eapply (fspare_one' _ _ _ (edual o) _ _ Htk); [|exact Hφs|done]. apply elem_of_difference.
        split; [by apply elem_of_dom_2 in Hφs|by rewrite elem_of_singleton]. }
      assert (Htk' : ∀ M, edual o ∉ M → ktick i i M (Kk k) !! edual o = Some (htick h')).
      { intros M HM. unfold ktick. rewrite lookup_kmod, Kh'. simpl. rewrite decide_True; [done|]. rewrite Eh'. set_solver. }
      destruct σ as [o' w|o' w|o'|o' b|o' b|os].
      + destruct (decide (edual o ∈ fends w)) as [Hin|Hnin].
        * exfalso. destruct Hoo as (_ & HKc & _). subst Kc.
          apply (int_next k t e o ht (offer_term k i _ q' ∅ t e Hr' Hi Hti He) (ex_intro _ a1 (conj Ha Ho))).
          -- rewrite HK. apply koffer_keep; [done|done|rewrite Eht; done].
          -- rewrite Hr', Hq'. simpl. intros Hx. apply elem_of_union in Hx as [Hx|Hx]; [|set_solver].
             apply elem_of_difference in Hx as [_ Hx]. apply Hx. unfold fchans. apply elem_of_map.
             exists (edual o). split; [by rewrite ech_edual|done].
          -- done.
        * left. apply Hdrop; [done|]. apply (kval_tick' _ _ _ h' m (htick h') Kh' Hm (Htick o' eq_refl)); [|done].
          rewrite HK. simpl. unfold kact. rewrite lookup_insert_ne by (intros Hx; apply Hns; simpl; set_solver).
          unfold ktick. rewrite lookup_kmod.
          assert (mrem (fends w) (Kk k) !! edual o = Some h') as -> by (by apply lookup_mrem_Some).
          simpl. rewrite decide_True; [done|]. rewrite Eh'. set_solver.
      + left. apply Hdrop; [done|]. apply (kval_tick' _ _ _ h' m (htick h') Kh' Hm (Htick o' eq_refl)); [|done].
        rewrite HK. simpl. apply lookup_union_Some_l. unfold kact. rewrite lookup_insert_ne by (intros Hx; apply Hns; simpl; set_solver).
        by apply Htk'.
      + left. apply Hdrop; [done|]. apply (kval_tick' _ _ _ h' m (htick h') Kh' Hm (Htick o' eq_refl)); [|done].
        rewrite HK. simpl. unfold ktick. rewrite lookup_kmod.
        assert (mrem {[o']} (Kk k) !! edual o = Some h') as -> by (apply lookup_mrem_Some; split; [done|intros Hx; apply Hns; simpl; set_solver]).
        simpl. rewrite decide_True; [done|]. rewrite Eh'. set_solver.
      + left. apply Hdrop; [done|]. apply (kval_tick' _ _ _ h' m (htick h') Kh' Hm (Htick o' eq_refl)); [|done].
        rewrite HK. simpl. unfold kact. rewrite lookup_insert_ne by (intros Hx; apply Hns; simpl; set_solver).
        by apply Htk'.
      + left. apply Hdrop; [done|]. apply (kval_tick' _ _ _ h' m (htick h') Kh' Hm (Htick o' eq_refl)); [|done].
        rewrite HK. simpl. unfold kact. rewrite lookup_insert_ne by (intros Hx; apply Hns; simpl; set_solver).
        by apply Htk'.
      + right. apply Hconv, Hright; [done| |].
        * rewrite HK. simpl. apply lookup_mrem_Some. done.
        * intros _. exists es, a2. split_and!; [done|done|]. apply offers_link in Hoff as (o1 & o2 & -> & _). done. }
    (* a τ step *)
    rewrite HK in Hright, Hdrop.
    rewrite Hl in Ht. simpl in Ht.
    pose proof (tau_ev_ends k ev Hst Hct) as Hen.
    assert (Hnl : (∀ u α o1 o2, ev ≠ EvSolo u α (PickLink o1 o2)) → rend (r (S k)) t = Some o).
    { intros Hne. apply (rend_of' _ t e a1 o); [|done|done].
      by apply (istep_other_eq _ _ _ t e (proj1 Hst) Ht). }
    destruct (istep_event _ _ _ (proj1 Hst)) as [(u & α & -> & [-> | ->])|[(u & c & ->)|[(u & j & v & ->)
      |[(i & j & o' & w & ->)|[(i & j & o' & ->)|[(i & j & o' & b & ->)|[(u & o1 & o2 & ->)|(u & σ & ->)]]]]]]].
    - right. apply Hconv, Hright; [(apply Hnl; intros ?????; discriminate)|exact Kh'|].
      intros Hsu. rewrite Hl in Hsu. exact (istep_free_actor _ _ _ s (proj1 Hst) ltac:(cbn; discriminate) Hsu).
    - (* a force: the counters of the actor tick (F-Force) *)
      destruct (decide (s = u)) as [->|Hsu].
      + left. apply Hdrop; [(apply Hnl; intros ?????; discriminate)|].
        destruct (istep_force_inv _ _ _ _ (proj1 Hst)) as (eu & e' & Heu & Hsu).
        rewrite <-(Hq k) in Heu. pose proof (ol_force _ _ _ _ _ _ _ _ _ Hs u eu e' Heu Hsu) as Hsp.
        assert (1 ≤ m) as H1.
        { eapply (fspare_one' _ _ _ (edual o) _ _ Hsp); [by apply elem_of_dom_2 in Hφs|exact Hφs|done]. }
        apply (kval_tick' _ _ _ h' m (htick h') Kh' Hm H1); [|done].
        cbn [own_next]. unfold ktick. rewrite lookup_kmod, Kh'. simpl.
        rewrite decide_True; [done|]. rewrite Eh'. set_solver.
      + right. apply Hconv, Hright; [(apply Hnl; intros ?????; discriminate)| |].
        * apply (own_next_keep tc _ _ s); [exact Hen|intros ?????; discriminate|simpl; set_solver|done|done].
        * intros Hx. rewrite Hl in Hx. simpl in Hx. exfalso. apply Hsu. set_solver.
    - right. apply Hconv, Hright; [(apply Hnl; intros ?????; discriminate)| |].
      + cbn [own_next]. destruct Hen as [Hp1 Hp2]. unfold knew. pose proof (elem_of_dom_2 _ _ _ Kh') as Hd.
        rewrite !lookup_insert_ne; [done|intros Hx; rewrite <-Hx in Hd; done|intros Hx; rewrite <-Hx in Hd; done].
      + intros Hsu. rewrite Hl in Hsu. exact (istep_free_actor _ _ _ s (proj1 Hst) ltac:(cbn; discriminate) Hsu).
    - destruct (istep_spawn_inv _ _ _ _ _ (proj1 Hst)) as (eu & e' & Heu & Hsu & Hj & Hj' & Hdom).
      destruct (decide (edual o ∈ fends v)) as [HM|HM].
      + (* the dual end goes to the child at its counter: the holder
           changes to a child of the old one *)
        right. assert (s = u) as ->.
        { simpl in Hen. exact (owns_unique _ _ _ _ (ex_intro _ h' (conj Kh' Eh')) (Hen _ HM)). }
        assert (HK' : own_next tc (EvSolo u (LSpawn v) (PickChild j)) (Kk k) !! edual o =
                      Some (Hold j h'.(h_pt) h'.(h_ctr) h'.(h_cap))).
        { cbn [own_next]. rewrite lookup_kspawn, Kh'. simpl. by rewrite decide_True. }
        assert (Hr' : rend (r (S k)) t = Some o) by (apply Hnl; intros ?????; discriminate).
        assert (Hown_u : ∀ s0, wt k t s0 → s0 = u).
        { intros s0 (_ & o0 & Ho0 & Hown). rewrite Hr in Ho0. injection Ho0 as <-.
          exact (owns_unique _ _ _ _ Hown (ex_intro _ h' (conj Kh' Eh'))). }
        split_and!.
        * unfold fu. rewrite Hr', Hr, HK. unfold kval. by rewrite HK', Kh'.
        * intros s0 Hw0 Hs0. exfalso. apply Hs0. rewrite (Hown_u s0 Hw0), Hl. simpl. set_solver.
        * intros s0 Hw0 Hs0. rewrite (Hown_u s0 Hw0) in Hs0 |- *.
          split; [apply (istep_free_actor _ _ _ u (proj1 Hst) ltac:(cbn; discriminate)); simpl; set_solver|].
          intros s' (_ & o0 & Ho0 & Hown). rewrite Hr' in Ho0. injection Ho0 as <-.
          destruct Hown as (h0 & Kh0 & E0). rewrite HK, HK' in Kh0. injection Kh0 as <-. simpl in E0. subst s'.
          right. exists eu, (App v EUnit). split_and!; [exact Heu|exact Hj'|].
          right. destruct (tstep_cerase _ _ _ Hsu) as (x' & Hx' & _). exists (cerase v), x'.
          split; [exact Hx'|]. unfold cerase. simpl. by rewrite emap_emap.
      + right. apply Hconv, Hright; [(apply Hnl; intros ?????; discriminate)| |].
        * cbn [own_next]. rewrite lookup_kspawn, Kh'. simpl. by rewrite decide_False.
        * intros Hsu'. rewrite Hl in Hsu'. exact (istep_free_actor _ _ _ s (proj1 Hst) ltac:(cbn; discriminate) Hsu').
    - simpl in Hen. destruct Hen as (H1 & H2 & H3).
      destruct (decide (s = i ∨ s = j)) as [Hsij|Hsij].
      + left. apply Hdrop; [(apply Hnl; intros ?????; discriminate)|].
        assert (edual o ≠ o') as Hn1.
        { intros Hx. assert (owns (Kk k) o j) as Hoj by (rewrite <-(edual_edual o), Hx; exact H2).
          rewrite <-(owns_unique _ _ _ _ (ex_intro _ ht (conj Kht Eht)) Hoj) in Ht. set_solver. }
        assert (edual o ≠ edual o') as Hn2.
        { intros Hx. apply edual_inj in Hx. subst o'.
          rewrite <-(owns_unique _ _ _ _ (ex_intro _ ht (conj Kht Eht)) H1) in Ht. set_solver. }
        set (pq := if decide (s = i) then o' else edual o').
        assert (ev_end (EvSync i j (SSend o' w)) s = Some pq) as Hp'.
        { simpl. unfold pq. destruct (decide (s = i)); [done|]. rewrite decide_True; [done|]. tauto. }
        assert ((r k).2 !! s = Some es) as Hes2 by exact Hes.
        destruct (istep_sync_step _ _ _ s es pq (proj1 Hst) Hp' Hes2) as (σ & es' & Hσ & Hae).
        pose proof (ol_act _ _ _ _ _ _ _ _ _ Hs s es σ es' pq Hes0 Hσ Hae) as (_ & _ & Htick & _).
        assert (edual o ≠ pq) as Hnp by (unfold pq; destruct (decide (s = i)); done).
        assert (1 ≤ m) as Hm1.
        { eapply (fspare_one' _ _ _ (edual o) _ _ Htick); [|exact Hφs|done]. apply elem_of_difference.
          split; [by apply elem_of_dom_2 in Hφs|by rewrite elem_of_singleton]. }
        cbn [own_next]. destruct (ksync i j o' (pt_shift 1 (kpt (Kk k) o'))
          (pt_shift 1 (kpt (Kk k) (edual o'))) (fends w) (Kk k) !! edual o) as [h1|] eqn:Eh1.
        * apply (kval_tick' _ _ _ h' m h1 Kh' Hm Hm1 Eh1). rewrite lookup_ksync, !decide_False, Kh' in Eh1 by done.
          simpl in Eh1. injection Eh1 as <-. case_decide; [done|]. rewrite decide_True; [done|]. by rewrite Eh'.
        * rewrite lookup_ksync, !decide_False, Kh' in Eh1 by done. done.
      + right. apply Hconv, Hright; [(apply Hnl; intros ?????; discriminate)| |].
        * apply (own_next_keep tc _ _ s); [split_and!; done|intros ?????; discriminate|simpl; set_solver|done|done].
        * intros Hx. rewrite Hl in Hx. simpl in Hx. exfalso. apply Hsij. set_solver.
    - simpl in Hen. destruct Hen as (H1 & H2).
      destruct (decide (s = i ∨ s = j)) as [Hsij|Hsij].
      + left. apply Hdrop; [(apply Hnl; intros ?????; discriminate)|].
        assert (edual o ≠ o') as Hn1.
        { intros Hx. assert (owns (Kk k) o j) as Hoj by (rewrite <-(edual_edual o), Hx; exact H2).
          rewrite <-(owns_unique _ _ _ _ (ex_intro _ ht (conj Kht Eht)) Hoj) in Ht. set_solver. }
        assert (edual o ≠ edual o') as Hn2.
        { intros Hx. apply edual_inj in Hx. subst o'.
          rewrite <-(owns_unique _ _ _ _ (ex_intro _ ht (conj Kht Eht)) H1) in Ht. set_solver. }
        set (pq := if decide (s = i) then o' else edual o').
        assert (ev_end (EvSync i j (SClose o')) s = Some pq) as Hp'.
        { simpl. unfold pq. destruct (decide (s = i)); [done|]. rewrite decide_True; [done|]. tauto. }
        assert ((r k).2 !! s = Some es) as Hes2 by exact Hes.
        destruct (istep_sync_step _ _ _ s es pq (proj1 Hst) Hp' Hes2) as (σ & es' & Hσ & Hae).
        pose proof (ol_act _ _ _ _ _ _ _ _ _ Hs s es σ es' pq Hes0 Hσ Hae) as (_ & _ & Htick & _).
        assert (edual o ≠ pq) as Hnp by (unfold pq; destruct (decide (s = i)); done).
        assert (1 ≤ m) as Hm1.
        { eapply (fspare_one' _ _ _ (edual o) _ _ Htick); [|exact Hφs|done]. apply elem_of_difference.
          split; [by apply elem_of_dom_2 in Hφs|by rewrite elem_of_singleton]. }
        apply (kval_tick' _ _ _ h' m (htick h') Kh' Hm Hm1); [|done].
        cbn [own_next]. unfold ktick. rewrite lookup_kmod, !lookup_delete_ne by done. rewrite Kh'. simpl.
        rewrite decide_True; [done|]. rewrite Eh'. set_solver.
      + right. apply Hconv, Hright; [(apply Hnl; intros ?????; discriminate)| |].
        * apply (own_next_keep tc _ _ s); [split; done|intros ?????; discriminate|simpl; set_solver|done|done].
        * intros Hx. rewrite Hl in Hx. simpl in Hx. exfalso. apply Hsij. set_solver.
    - simpl in Hen. destruct Hen as (H1 & H2).
      destruct (decide (s = i ∨ s = j)) as [Hsij|Hsij].
      + left. apply Hdrop; [(apply Hnl; intros ?????; discriminate)|].
        assert (edual o ≠ o') as Hn1.
        { intros Hx. assert (owns (Kk k) o j) as Hoj by (rewrite <-(edual_edual o), Hx; exact H2).
          rewrite <-(owns_unique _ _ _ _ (ex_intro _ ht (conj Kht Eht)) Hoj) in Ht. set_solver. }
        assert (edual o ≠ edual o') as Hn2.
        { intros Hx. apply edual_inj in Hx. subst o'.
          rewrite <-(owns_unique _ _ _ _ (ex_intro _ ht (conj Kht Eht)) H1) in Ht. set_solver. }
        set (pq := if decide (s = i) then o' else edual o').
        assert (ev_end (EvSync i j (SSel o' b)) s = Some pq) as Hp'.
        { simpl. unfold pq. destruct (decide (s = i)); [done|]. rewrite decide_True; [done|]. tauto. }
        assert ((r k).2 !! s = Some es) as Hes2 by exact Hes.
        destruct (istep_sync_step _ _ _ s es pq (proj1 Hst) Hp' Hes2) as (σ & es' & Hσ & Hae).
        pose proof (ol_act _ _ _ _ _ _ _ _ _ Hs s es σ es' pq Hes0 Hσ Hae) as (_ & _ & Htick & _).
        assert (edual o ≠ pq) as Hnp by (unfold pq; destruct (decide (s = i)); done).
        assert (1 ≤ m) as Hm1.
        { eapply (fspare_one' _ _ _ (edual o) _ _ Htick); [|exact Hφs|done]. apply elem_of_difference.
          split; [by apply elem_of_dom_2 in Hφs|by rewrite elem_of_singleton]. }
        cbn [own_next]. destruct (ksync i j o' (sel_pt (kpt (Kk k) o') b)
          (bra_pt (kpt (Kk k) (edual o')) b) ∅ (Kk k) !! edual o) as [h1|] eqn:Eh1.
        * apply (kval_tick' _ _ _ h' m h1 Kh' Hm Hm1 Eh1). rewrite lookup_ksync, !decide_False, Kh' in Eh1 by done.
          simpl in Eh1. injection Eh1 as <-. rewrite decide_False by set_solver. rewrite decide_True; [done|].
          by rewrite Eh'.
        * rewrite lookup_ksync, !decide_False, Kh' in Eh1 by done. done.
      + right. apply Hconv, Hright; [(apply Hnl; intros ?????; discriminate)| |].
        * apply (own_next_keep tc _ _ s); [split; done|intros ?????; discriminate|simpl; set_solver|done|done].
        * intros Hx. rewrite Hl in Hx. simpl in Hx. exfalso. apply Hsij. set_solver.
    - (* a link: no counter changes, the dual end of a linked end changes *)
      simpl in Ht. assert (t ≠ u) as Htu by set_solver.
      simpl in Hen. destruct Hen as (H1 & H2 & H12).
      destruct (istep_link_inv _ _ _ _ _ _ (proj1 Hst)) as (eu & e' & Heu & Hsu).
      pose proof (istep_link_other _ _ _ _ _ _ t e (proj1 Hst) Htu He) as He'.
      assert (o ≠ o1) as Ho1 by (eapply owns_ne; [exact Kht|exact Eht|exact H1|done]).
      assert (o ≠ o2) as Ho2 by (eapply owns_ne; [exact Kht|exact Eht|exact H2|done]).
      cbn [own_next] in HK. change (delete o1 (delete o2 (Kk k))) with (kdel2 o1 o2 (Kk k)) in HK.
      destruct H1 as (h1 & Kh1 & Eh1). destruct H2 as (h2 & Kh2 & Eh2).
      assert (Hcap : ∀ x h, Kk k !! x = Some h → fle h.(h_ctr) h.(h_cap) ∧ fle h.(h_cap) (Some N))
        by exact (sp_cap _ _ _ _ _ _ _ _ Hs).
      assert (Hts : ∀ x h h0, Kk k !! x = Some h → Kk k !! edual x = Some h0 →
                ech x ∈ (r k).1 → tsum_ok (Some N) h.(h_cap) h0.(h_cap)).
      { intros x h h0 H1 H2 H3. rewrite <-(Hq k) in H3. exact (os_tsum _ _ _ _ _ _ _ _ _ Hs x h h0 H1 H2 H3). }
      assert (Hlok : lok (Some N) (ctrs (Kk k) u) ({[o1]} ∪ {[o2]})).
      { rewrite <-(Hq k) in Heu. exact (ol_lok _ _ _ _ _ _ _ _ _ Hs u eu _ e' Heu Hsu). }
      assert (G1 : ctrs (Kk k) u !! o1 = Some (hctr h1)) by (apply lookup_ctrs; by exists h1).
      assert (G2 : ctrs (Kk k) u !! o2 = Some (hctr h2)) by (apply lookup_ctrs; by exists h2).
      destruct (Hlok o1 o2 _ _ eq_refl H12 G1 G2) as [L1 L2]. simpl in L1, L2.
      destruct (decide (edual o = o1)) as [Eo1|Ne1]; [|destruct (decide (edual o = o2)) as [Eo2|Ne2]].
      + (* t waits on the dual end of o1, which now faces the dual end of o2 *)
        left. subst o1. rewrite Kh' in Kh1. injection Kh1 as <-.
        assert (o2 ≠ edual (edual o)) as Hn2 by (rewrite edual_edual; done).
        assert (Hc : csub (edual o) o2 o = o2) by (unfold csub; rewrite edual_edual, decide_True; done).
        assert (rend (r (S k)) t = Some o2) as Hr'.
        { rewrite <-Hc. exact (rend_emap' _ t (csub (edual o) o2) e a1 o He' Ha Ho). }
        assert (edual o2 ≠ edual o) as Hd1 by (intros Hx; apply Ho2; symmetry; by apply edual_inj).
        assert (edual o2 ≠ o2) as Hd2 by apply edual_ne.
        assert (Hc2 : csub (edual o) o2 (edual o2) = edual o2).
        { apply csub_eq_off; [|done]. rewrite edual_edual. intros Hx. apply H12. by rewrite <-Hx, edual_edual. }
        destruct (decide (ech o2 ∈ (r k).1)) as [Hech2|Hech2].
        2: { exfalso. assert (act (emap (csub (edual o) o2) e) = Some (amap (csub (edual o) o2) a1)) as Hae by (by rewrite act_emap, Ha).
             assert (aend (amap (csub (edual o) o2) a1) = Some o2) as Hao by (pose proof (aend_amap (csub (edual o) o2) a1 o Ho) as Hx; rewrite Hc in Hx; exact Hx).
             apply (int_next k t (emap (csub (edual o) o2) e) o2 ht He' (ex_intro _ _ (conj Hae Hao))).
             - pose proof (link_lookup' (Kk k) (edual o) o2 o Ho1 Ho2) as Hx. rewrite Hc in Hx. rewrite HK, Hx. exact Kht.
             - rewrite (proj2 (istep_link_C _ _ _ _ _ _ (proj1 Hst))). set_solver.
             - exact HI'. }
        destruct (Kk k !! edual o2) as [r2|] eqn:Kr2.
        2: { exfalso. assert (edual o2 ∈ dom (Kk k)) as Hd by (apply (os_pair _ _ _ _ _ _ _ _ _ Hs); [by apply elem_of_dom_2 in Kh2|by rewrite (Hq k)]).
             apply elem_of_dom in Hd as [? Hx]. congruence. }
        destruct (lgt_tsum_lt N m _ _ (eq_ind _ (λ x, lgt (Some N) x _) L1 _ Hm) (Hts o2 h2 r2 Kh2 Kr2 Hech2)) as (kr & Ekr & Hkr).
        unfold fu. rewrite Hr', Hr, HK. unfold kval.
        rewrite <-Hc2, link_lookup' by done. rewrite Kr2, Kh', Hm.
        destruct (Hcap _ r2 Kr2) as [Hc3 _]. rewrite Ekr in Hc3. simpl.
        destruct (h_ctr r2) as [c2|]; simpl in *; lia.
      + (* t waits on o2, whose dual end is now the dual end of o1 *)
        left. subst o2. rewrite Kh' in Kh2. injection Kh2 as <-.
        assert (o ≠ edual o1) as Hn1 by (intros Hx; apply Ne1; by rewrite Hx, edual_edual).
        assert (Hc : csub o1 (edual o) o = o) by (apply csub_eq_off; done).
        assert (rend (r (S k)) t = Some o) as Hr'.
        { rewrite <-Hc. exact (rend_emap' _ t (csub o1 (edual o)) e a1 o He' Ha Ho). }
        assert (edual o1 ≠ o1) as Hd1 by apply edual_ne.
        assert (edual o1 ≠ edual o) as Hd2 by (intros Hx; apply Ho1; symmetry; by apply edual_inj).
        assert (Hc1 : csub o1 (edual o) (edual o1) = edual o) by (unfold csub; by rewrite decide_True).
        destruct (Kk k !! edual o1) as [r1|] eqn:Kr1.
        2: { exfalso. assert (edual o1 ∈ dom (Kk k)) as Hd by (apply (os_pair _ _ _ _ _ _ _ _ _ Hs); [by apply elem_of_dom_2 in Kh1|rewrite (Hq k); exact (proj1 (istep_link_C _ _ _ _ _ _ (proj1 Hst)))]).
             apply elem_of_dom in Hd as [? Hx]. congruence. }
        destruct (lgt_tsum_lt N m _ _ (eq_ind _ (λ x, lgt (Some N) x _) L2 _ Hm) (Hts o1 h1 r1 Kh1 Kr1 (proj1 (istep_link_C _ _ _ _ _ _ (proj1 Hst))))) as (kr & Ekr & Hkr).
        assert (Hlk : kmapr (csub o1 (edual o)) (kdel2 o1 (edual o) (Kk k)) !! edual o = Kk k !! edual o1).
        { rewrite <-(link_lookup' _ o1 (edual o) (edual o1)) by done. by rewrite Hc1. }
        unfold fu. rewrite Hr', Hr, HK. unfold kval.
        rewrite Hlk. rewrite Kr1, Kh', Hm.
        destruct (Hcap _ r1 Kr1) as [Hc3 _]. rewrite Ekr in Hc3. simpl.
        destruct (h_ctr r1) as [c1|]; simpl in *; lia.
      + (* the link does not touch the dual end of t *)
        right. apply Hconv. assert (o ≠ edual o1) as Hn1 by (intros Hx; apply Ne1; by rewrite Hx, edual_edual).
        assert (Hc : csub o1 o2 o = o) by (apply csub_eq_off; done).
        assert (edual o ≠ edual o1) as Hd by (intros Hx; apply Ho1; by apply edual_inj).
        assert (Hc' : csub o1 o2 (edual o) = edual o) by (apply csub_eq_off; done).
        apply Hright.
        * rewrite <-Hc. exact (rend_emap' _ t (csub o1 o2) e a1 o He' Ha Ho).
        * cbn [own_next]. change (delete o1 (delete o2 (Kk k))) with (kdel2 o1 o2 (Kk k)).
          rewrite <-Hc', link_lookup' by done. exact Kh'.
        * intros Hsu'. rewrite Hl in Hsu'. exact (istep_free_actor _ _ _ s (proj1 Hst) ltac:(cbn; discriminate) Hsu').
    - exfalso. by destruct Hst as [_ Hτ].  Qed.


  (** ** (L1) *)

  Lemma c_l1 (Hnst : ∀ t k, ¬ tstarve ρ t k) : ∀ i t, pend (r i) t → ∃ j, i ≤ j ∧ t ∈ lparts (l j).
  Proof.
    assert (HW0 : wranked (or_W ρ 0)) by (destruct Hρ as (_ & _ & -> & _); exact HRk).
    exact (o_criterion EM r l o_other c_free Hfair I (c_int Hnst) c_adm wt c_has c_hact c_pers
      nat lt fu lt_wf c_fuel point (wchain_lt (or_W ρ)) we (wchain_lt_wf (or_W ρ) sk_W HW0) c_stab c_rank c_acc).
  Qed.

End oterm.

(** (L1) along every open-fair run that carries the open soup. *)
Theorem oruns_rl1 (EM : FairRun.excluded_middle) N T R Ψ0 p : wranked R →
  ∀ rr, orun_of live (Some N) (λ _ _ _ _, True) R Ψ0 p rr → ofair rr →
    ∀ sk : nat → lfstate, (∀ k, s_q (sk k) = or_q rr k) →
    (∀ k, ∃ A U, oinv N T (or_Ψ rr k) (or_W rr k) (sk k) A U) →
    (∀ k, osuccK (sk k) (OpenRun.or_l rr k) (s_K (sk (S k)))) → rl1 rr.
Proof.
  intros HRk rr Hρ Hf sk Hq Hinv Hsucc Hns i t Hp.
  exact (c_l1 EM N T R HRk Ψ0 p rr Hρ Hf sk Hq Hinv Hsucc Hns i t Hp).
Qed.
