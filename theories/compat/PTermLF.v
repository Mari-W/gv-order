(** * P-Term at mode [Some N], the environments of a single thread

    A single thread i in E at mode [Some N] over its environment Θ is read
    by P over the held ends [tag i Θ], every end held by i. This file has
    the bookkeeping: [tag], the invariant [pth] of Θ (the conditions of
    [sth] on the protocols and points, every credit finite and within its
    tickets, every ticket within N, the two ends of a restricted channel a
    pair), the steps of a configuration of one thread ([istep_one]), and
    the transport of the invariant along the steps of E. E ticks every
    credit at an action while the update of P keeps idle entries, so P
    reads the held ends after a step above the environment of E
    ([hcup_tick], [Pm_cup]). The clauses are in compat/PTermLF2.v. *)

From GV Require Export compat.PTerm.

(** ** The held ends of a single thread *)

Definition tag (i : nat) (Θ : menv) : held := (λ en : mentry, (i, en)) <$> Θ.

Section tag.
  Implicit Types (Θ : menv).

  Lemma lookup_tag i Θ o : tag i Θ !! o = (λ en : mentry, (i, en)) <$> Θ !! o.
  Proof. unfold tag. by rewrite lookup_fmap. Qed.

  Lemma lookup_tag_Some i Θ o he : tag i Θ !! o = Some he ↔ ∃ en, Θ !! o = Some en ∧ he = (i, en).
  Proof.
    rewrite lookup_tag. split; [intros (en & ? & ?)%fmap_Some; eauto|].
    intros (en & -> & ->). done.
  Qed.

  Lemma lookup_tag_Some' i Θ o t en : tag i Θ !! o = Some (t, en) ↔ Θ !! o = Some en ∧ t = i.
  Proof.
    rewrite lookup_tag_Some. split; [intros (en' & H & [=]); subst; done|].
    intros [H ->]. eauto.
  Qed.

  Lemma hview_tag i Θ : hview (tag i Θ) = Θ.
  Proof.
    apply map_eq. intros o. rewrite lookup_hview, lookup_tag. by destruct (Θ !! o).
  Qed.

  Lemma dom_tag i Θ : dom (tag i Θ) = dom Θ.
  Proof. apply dom_fmap_L. Qed.

  Lemma tag_insert i Θ o en : tag i (<[o := en]> Θ) = <[o := (i, en)]> (tag i Θ).
  Proof. apply fmap_insert. Qed.

  Lemma tag_delete i Θ o : tag i (delete o Θ) = delete o (tag i Θ).
  Proof. apply fmap_delete. Qed.

  Lemma tag_union i Θ1 Θ2 : tag i (Θ1 ∪ Θ2) = tag i Θ1 ∪ tag i Θ2.
  Proof. apply map_fmap_union. Qed.

  Lemma tag_gren i h Θ : kinj h Θ → gren h (tag i Θ) = tag i (gren h Θ).
  Proof. intros Hk. unfold tag. by rewrite gren_fmap. Qed.

  Lemma holds_tag i Θ t o : holds (tag i Θ) t o ↔ o ∈ dom Θ ∧ t = i.
  Proof.
    unfold holds. split.
    - intros [en H]. apply lookup_tag_Some' in H as [H ->]. split; [by eapply elem_of_dom_2|done].
    - intros [[en H]%elem_of_dom ->]. exists en. by apply lookup_tag_Some'.
  Qed.
End tag.

(** ** The interface *)

Definition mfiltC (C : gset chan) (Θ : menv) : menv := filter (λ oe : cend * mentry, ech oe.1 ∉ C) Θ.

Lemma mfiltC_lookup C Θ o en : mfiltC C Θ !! o = Some en ↔ Θ !! o = Some en ∧ ech o ∉ C.
Proof. unfold mfiltC. by rewrite map_lookup_filter_Some. Qed.

Lemma hifc_tag C i Θ : hifc C (tag i Θ) = mfiltC C Θ.
Proof. unfold hifc, mfiltC. by rewrite hview_tag. Qed.

Lemma mproj_mfiltC C Θ : mproj (mfiltC C Θ) = filter (λ oe : cend * (sty * point), ech oe.1 ∉ C) (mproj Θ).
Proof. by apply mproj_filter. Qed.

Lemma iface_sth C i Θ Σ ΘB : sth (mproj Θ) Σ ΘB C → mproj (hifc C (tag i Θ)) = Σ.
Proof. intros Hs. rewrite hifc_tag, mproj_mfiltC. symmetry. exact (sth_if _ _ _ _ Hs). Qed.

(** ** The invariant of the environment of a single thread *)

Definition mcap (N : fuel) (Θ : menv) : Prop :=
  ∀ o en, Θ !! o = Some en → is_Some en.2.1 ∧ fle en.2.1 en.2.2 ∧ fle en.2.2 N.

Definition mdp (N : fuel) (C : gset chan) (Θ : menv) : Prop :=
  ∀ o en en', ech o ∈ C → Θ !! o = Some en → Θ !! edual o = Some en' → mpairi N en en'.

Definition pth (N : fuel) (C : gset chan) (Θ : menv) : Prop :=
  (∃ Σ ΘB, sth (mproj Θ) Σ ΘB C) ∧ mcap N Θ ∧ mdp N C Θ.

Lemma mwf_le (A B : menv) : A ⊆ B → mwf B → mwf A.
Proof. intros Hs H o en Ho. apply (H o). by eapply lookup_weaken. Qed.

Lemma mcap_le N (A B : menv) : A ⊆ B → mcap N B → mcap N A.
Proof. intros Hs H o en Ho. apply (H o). by eapply lookup_weaken. Qed.

Lemma mcap_mwf N Θ : mcap N Θ → mwf Θ.
Proof. intros H o en Ho. by destruct (H o en Ho) as (_ & ? & _). Qed.

Lemma lookup_mtick (Θ : menv) o : mtick Θ !! o = (λ en : mentry, (en.1, ctick en.2)) <$> Θ !! o.
Proof. unfold mtick. by rewrite lookup_fmap. Qed.

Lemma ftick_le a : fle (ftick a) a.
Proof. destruct a; simpl; [lia|done]. Qed.

Lemma ftick_some a : is_Some a → is_Some (ftick a).
Proof. intros [k ->]. by eexists. Qed.

Lemma mcap_mtick N Θ : mcap N Θ → mcap N (mtick Θ).
Proof.
  intros H o en Ho. rewrite lookup_mtick in Ho. destruct (Θ !! o) as [e0|] eqn:E; [|done].
  simpl in Ho. injection Ho as <-. destruct (H o e0 E) as (A & B & D). simpl.
  split_and!; [by apply ftick_some|eapply fle_trans; [apply ftick_le|done]|done].
Qed.

Lemma mdp_mtick N C Θ : mdp N C Θ → mdp N C (mtick Θ).
Proof.
  intros H o en en' Hc H1 H2. rewrite lookup_mtick in H1, H2.
  destruct (Θ !! o) as [e1|] eqn:E1; [|done]. destruct (Θ !! edual o) as [e2|] eqn:E2; [|done].
  simpl in H1, H2. injection H1 as <-. injection H2 as <-. exact (H o e1 e2 Hc E1 E2).
Qed.

Lemma mdp_sub N C C' (Θ Θ' : menv) : C' ⊆ C → Θ' ⊆ Θ → mdp N C Θ → mdp N C' Θ'.
Proof.
  intros HC HΘ H o en en' Hc H1 H2. apply (H o); [set_solver|by eapply lookup_weaken|by eapply lookup_weaken].
Qed.

Lemma mpair_tick_l N en en' : mpairi N en en' → mpairi N (en.1, ctick en.2) en'.
Proof. done. Qed.

Lemma mpair_tick_r N en en' : mpairi N en en' → mpairi N en (en'.1, ctick en'.2).
Proof. done. Qed.

(** ** Raising the held ends above the environment of E *)

Lemma fpred_le a : fle (fpred a) a.
Proof. destruct a; simpl; [lia|done]. Qed.

(** E ticks every credit, the update of P every non-idle credit of the
    actor outside X. *)
Lemma hcup_tick i X Θ : mwf Θ → hcup (tag i (mtick Θ)) (hlmax i X (tag i Θ)).
Proof.
  intros Hw. split.
  - unfold hlmax. rewrite dom_imap_some, !dom_tag, dom_mtick. done.
  - intros o t S x a m E. apply lookup_tag_Some' in E as [E ->]. rewrite lookup_mtick in E.
    destruct (Θ !! o) as [[[S0 x0] [a0 m0]]|] eqn:E0; [|done]. simpl in E. injection E as <- <- <- <-.
    pose proof (Hw o _ E0) as Hw0. simpl in Hw0.
    rewrite lookup_hlmax, lookup_tag, E0. simpl. case_decide.
    + exists (fpred a0). split_and!; [done| |intros _; eapply fle_trans; [apply fpred_le|done]|].
      * destruct a0; simpl; [lia|done].
      * destruct a0; simpl; [by eexists|by intros [? ?]].
    + exists a0. split_and!; [done|apply ftick_le|by intros _|].
      destruct a0; simpl; [by eexists|by intros [? ?]].
Qed.

(** The non-idle ends with a unit to spare can pay the decrement. *)
Lemma hpay_fspare i X Θ (Y : gset cend) : dom Θ ∖ X ⊆ Y → fspare (mpen Θ) (mctr Θ) Y → hpay i X (tag i Θ).
Proof.
  intros HY Hf o en E Ho Hid. apply lookup_tag_Some' in E as [E _].
  assert (fle (Some 1) en.2.1) as H1.
  { apply (Hf o en.2).
    - apply HY. apply elem_of_difference. split; [by eapply elem_of_dom_2|done].
    - unfold mctr. by rewrite lookup_fmap, E.
    - intros (S & HS & Hi). apply Hid. unfold mpen in HS. rewrite lookup_fmap, E in HS. by injection HS as <-. }
  destruct en as [? [[k|] ?]]; simpl in H1; [|by exists None]. exists (Some (k - 1)). unfold flt. simpl. lia.
Qed.

(** ** The steps of a configuration of one thread *)

Lemma soup_one i e : soup {[i := e]} = {[+ e +]}.
Proof. rewrite <-insert_empty, (soup_insert ∅ i e) by apply lookup_empty. by rewrite soup_empty, (left_id_L ∅ (⊎)). Qed.

Lemma erase_one C i e : erase (C, {[i := e]}) = (C, {[+ e +]}).
Proof. unfold erase. simpl. by rewrite soup_one. Qed.

Lemma istep_one C i e ev q' : istep (C, {[i := e]}) ev q' →
  (∃ α e', ev = EvSolo i α PickNone ∧ beta_lbl α ∧ tstep e α e' ∧ q' = (C, {[i := e']})) ∨
  (∃ c e', ev = EvSolo i (LNew c) PickNone ∧ tstep e (LNew c) e' ∧ c ∉ C ∧ q' = (C ∪ {[c]}, {[i := e']})) ∨
  (∃ j v e', ev = EvSolo i (LSpawn v) (PickChild j) ∧ j ≠ i ∧ tstep e (LSpawn v) e' ∧
     q' = (C, <[j := App v EUnit]> {[i := e']})) ∨
  (∃ o1 o2 e', ev = EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2) ∧
     tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' ∧ ech o1 ∈ C ∧
     q' = (C ∖ {[ech o1]}, {[i := emap (csub o1 o2) e']})) ∨
  (∃ σ e', ev = EvOffer i σ ∧ tstep e (LSess σ) e' ∧ subjs σ ## C ∧ q' = (C ∖ sentc σ, {[i := e']})).
Proof.
  intros Hst. inversion Hst; subst;
    repeat match goal with H : _ !! _ = Some _ |- _ => apply lookup_singleton_Some in H as [? ?]; subst end;
    try congruence.
  - left. eexists _, _. split_and!; [done|done|done|]. by rewrite insert_singleton_eq.
  - right; left. eexists _, _. split_and!; [done|done|done|]. by rewrite insert_singleton_eq.
  - do 2 right; left. match goal with H : _ !! _ = None |- _ => apply lookup_singleton_None in H end.
    eexists _, _, _. split_and!; [done|done|done|]. by rewrite insert_singleton_eq.
  - do 3 right; left. eexists _, _, _. split_and!; [done|done|done|]. by rewrite insert_singleton_eq, map_fmap_singleton.
  - do 4 right. eexists _, _. split_and!; [done|done|done|]. by rewrite insert_singleton_eq.
Qed.

(** A session step makes a thread stable. *)
Lemma sess_stable e σ e' : tstep e (LSess σ) e' → stable_t e.
Proof.
  intros Hs α e'' Hs'. destruct (act_step _ _ _ Hs) as (a & Ha & Hoff).
  destruct (act_step _ _ _ Hs') as (a' & Ha' & Hoff'). rewrite Ha in Ha'. injection Ha' as <-.
  destruct α as [| | | |σ']; [..|by eauto]; destruct a; simpl in Hoff, Hoff'; done.
Qed.

(** ** Links *)

Lemma upair_eq (a b c d : cend) : ({[a]} ∪ {[b]} : gset cend) = {[c]} ∪ {[d]} → c ≠ d →
  (a = c ∧ b = d) ∨ (a = d ∧ b = c).
Proof.
  intros E Hne. assert (a ∈ ({[c]} ∪ {[d]} : gset cend)) as A1 by (rewrite <-E; set_solver).
  assert (b ∈ ({[c]} ∪ {[d]} : gset cend)) as A2 by (rewrite <-E; set_solver).
  assert (c ∈ ({[a]} ∪ {[b]} : gset cend)) as B1 by (rewrite E; set_solver).
  assert (d ∈ ({[a]} ∪ {[b]} : gset cend)) as B2 by (rewrite E; set_solver).
  set_solver.
Qed.

(** A link label read with the removed channel first. *)
Lemma link_norm_m (Θ : menv) o1 o2 p1 p2 S1 S2 x fm1 fm2 :
  ({[o1]} ∪ {[o2]}) = ({[p1]} ∪ {[p2]} : gset cend) → p1 ≠ p2 →
  Θ !! p1 = Some ((S1, x), fm1) → Θ !! p2 = Some ((S2, x‾), fm2) → sdual S1 S2 →
  ∃ A1 A2 y g1 g2, o1 ≠ o2 ∧ Θ !! o1 = Some ((A1, y), g1) ∧ Θ !! o2 = Some ((A2, y‾), g2) ∧ sdual A1 A2 ∧
    delete o1 (delete o2 Θ) = delete p1 (delete p2 Θ).
Proof.
  intros Hos Hne H1 H2 Hd.
  destruct (upair_eq _ _ _ _ Hos Hne) as [[-> ->]|[-> ->]].
  - exists S1, S2, x, fm1, fm2. split_and!; done.
  - exists S2, S1, x‾, fm2, fm1. rewrite pt_dual_dual. split_and!; [done|done|done|by apply sdual_sym|apply delete_delete].
Qed.

(** The counters of a link of two held ends at mode [Some N]. *)
Lemma link_cnt N (Θ : menv) o1 o2 p1 p2 e1 e2 :
  ({[o1]} ∪ {[o2]} : gset cend) = {[p1]} ∪ {[p2]} → p1 ≠ p2 → o1 ≠ o2 →
  Θ !! o1 = Some e1 → Θ !! o2 = Some e2 →
  plink (mpen Θ) ({[p1]} ∪ {[p2]}) ∧ lok N (mctr Θ) ({[p1]} ∪ {[p2]}) →
  ssub e1.1.1 (dual e2.1.1) ∧ lgt N e1.2.1 e2.2.2 ∧ lgt N e2.2.1 e1.2.2.
Proof.
  intros Hos Hne Hne' L1 L2 [(q1 & q2 & T1 & T2 & Eq & Nq & P1 & P2 & Hss) Hl].
  assert (mpen Θ !! o1 = Some e1.1.1) as M1 by (unfold mpen; by rewrite lookup_fmap, L1).
  assert (mpen Θ !! o2 = Some e2.1.1) as M2 by (unfold mpen; by rewrite lookup_fmap, L2).
  assert (mctr Θ !! o1 = Some e1.2) as C1 by (unfold mctr; by rewrite lookup_fmap, L1).
  assert (mctr Θ !! o2 = Some e2.2) as C2 by (unfold mctr; by rewrite lookup_fmap, L2).
  rewrite <-Hos in Eq, Hl. destruct (Hl o1 o2 e1.2 e2.2 eq_refl Hne' C1 C2) as [L12 L21].
  split; [|done]. destruct (upair_eq _ _ _ _ Eq Nq) as [[-> ->]|[-> ->]].
  - rewrite M1 in P1. rewrite M2 in P2. by injection P1 as <-; injection P2 as <-.
  - rewrite M2 in P1. rewrite M1 in P2. injection P1 as <-. injection P2 as <-. by apply plink_sym.
Qed.

(** The two ends of a restricted channel after a link of one of them
    with an end of another restricted channel. *)
Lemma mpair_link N e1 e1' e2 e2' :
  mpairi N e1 e1' → mpairi N e2 e2' → ssub e1.1.1 (dual e2.1.1) →
  lgt N e1.2.1 e2.2.2 → lgt N e2.2.1 e1.2.2 → fle e1.2.1 e1.2.2 → fle e2.2.1 e2.2.2 →
  mpairi N e1' e2'.
Proof.
  intros Q1 Q2 Hl L1 L2 W1 W2. destruct (decide (idle e1.1.1)) as [I1|I1].
  { assert (idle e2.1.1) as I2 by (apply idle_dual_f, (idle_ssub _ _ Hl), I1).
    right. split; [exact (mpairi_idle_l _ _ _ Q1 I1)|exact (mpairi_idle_l _ _ _ Q2 I2)]. }
  assert (¬ idle e2.1.1) as I2 by (intros I2; apply I1, (idle_ssub _ _ Hl), idle_dual_f, I2).
  destruct (mpairi_live _ _ _ Q1 I1) as [T1 P1]. destruct (mpairi_live _ _ _ Q2 I2) as [T2 P2]. left. split.
  - unfold tsum_ok, lgt in *. destruct N as [k|]; [|apply fle_inf].
    destruct e1 as [? [f1 m1]], e1' as [? [f1' m1']], e2 as [? [f2 m2]], e2' as [? [f2' m2']]; simpl in *.
    destruct f1, m1, m1', f2, m2, m2'; simpl in *; try done; lia.
  - apply pdual_sym in P1. eapply ssub_trans; [exact P1|]. eapply ssub_trans; [exact Hl|exact P2].
Qed.

Lemma ren_link_lookup (Θ : menv) o1 o2 k en : o1 ≠ o2 → o2 ≠ edual o1 →
  kinj (csub o1 o2) (delete o1 (delete o2 Θ)) →
  mren (csub o1 o2) (delete o1 (delete o2 Θ)) !! k = Some en ↔
  (k = o2 ∧ Θ !! edual o1 = Some en) ∨ (k ≠ o1 ∧ k ≠ o2 ∧ k ≠ edual o1 ∧ Θ !! k = Some en).
Proof.
  intros N12 N2 Hk. assert (edual o1 ≠ o1) as N11 by (destruct o1; discriminate). split.
  - intros H. destruct (gren_lookup_inv _ _ _ _ H) as (k0 & -> & H0).
    apply lookup_delete_Some in H0 as [Nk1 H0]. apply lookup_delete_Some in H0 as [Nk2 H0].
    unfold csub. case_decide as E1; [subst; left; done|]. case_decide as E2; [done|].
    right. split_and!; done.
  - intros [[-> H]|(Nk1 & Nk2 & Nk3 & H)].
    + assert (csub o1 o2 (edual o1) = o2) as Hc by (unfold csub; by rewrite decide_True).
      pose proof (gren_lookup (csub o1 o2) (delete o1 (delete o2 Θ)) (edual o1) en Hk) as G.
      rewrite Hc in G. apply G. rewrite !lookup_delete_ne by (by intros ?; subst). done.
    + assert (csub o1 o2 k = k) as Hc by (unfold csub; by rewrite !decide_False).
      pose proof (gren_lookup (csub o1 o2) (delete o1 (delete o2 Θ)) k en Hk) as G.
      rewrite Hc in G. apply G. by rewrite !lookup_delete_ne by done.
Qed.

(** The invariant after a link of a restricted end o1 with o2 ≠ o1‾. *)
Lemma link_pth N (Θ : menv) C o1 o2 e1 e2 :
  mcap N Θ → mdp N C Θ → o1 ≠ o2 → o2 ≠ edual o1 → ech o1 ∈ C →
  kinj (csub o1 o2) (delete o1 (delete o2 Θ)) →
  Θ !! o1 = Some e1 → Θ !! o2 = Some e2 →
  ssub e1.1.1 (dual e2.1.1) → lgt N e1.2.1 e2.2.2 → lgt N e2.2.1 e1.2.2 →
  mcap N (mren (csub o1 o2) (delete o1 (delete o2 Θ))) ∧
  mdp N (C ∖ {[ech o1]}) (mren (csub o1 o2) (delete o1 (delete o2 Θ))).
Proof.
  intros Hcap D0 Hne N2 Hc1 Hkm L1 L2 Hss L12 L21. pose proof (mcap_mwf _ _ Hcap) as W0. split.
  - intros k en Hk. apply (ren_link_lookup Θ o1 o2 k en Hne N2 Hkm) in Hk as [[_ Hk]|(_ & _ & _ & Hk)];
      by apply (Hcap _ _ Hk).
  - assert (∀ ea eb, Θ !! edual o1 = Some ea → Θ !! edual o2 = Some eb → ech o2 ∈ C → mpairi N ea eb) as Hnew.
    { intros ea eb Ea Eb Hc2. eapply mpair_link; [exact (D0 o1 e1 ea Hc1 L1 Ea)|exact (D0 o2 e2 eb Hc2 L2 Eb)
        |done|done|done|exact (W0 o1 e1 L1)|exact (W0 o2 e2 L2)]. }
    intros k en en' Hk1 E1 E2. apply elem_of_difference in Hk1 as [Hk1 Nk1].
    apply ren_link_lookup in E1; [|done|done|done]. apply ren_link_lookup in E2; [|done|done|done].
    destruct E1 as [[-> E1]|(Nk1' & Nk2 & Nk3 & E1)].
    + destruct E2 as [[E _]|(_ & _ & _ & E2)]; [exfalso; destruct o2; simpl in E; discriminate|]. by apply Hnew.
    + destruct E2 as [[E E2]|(_ & _ & _ & E2)].
      * apply mpairi_sym, Hnew; [done|by rewrite <-E, edual_edual|]. by rewrite <-E, ech_edual.
      * by apply (D0 k).
Qed.

Lemma lok_restr N (Θ Ψ : menv) os : Ψ ⊆ Θ → lok N (mctr Θ) os → lok N (mctr Ψ) os.
Proof.
  intros Hs Hl o1 o2 p1 p2 Hos Hne H1 H2. apply (Hl o1 o2 p1 p2 Hos Hne).
  - unfold mctr in *. rewrite lookup_fmap in H1 |- *. destruct (Ψ !! o1) eqn:E; [|done].
    by rewrite (lookup_weaken _ _ _ _ E Hs).
  - unfold mctr in *. rewrite lookup_fmap in H2 |- *. destruct (Ψ !! o2) eqn:E; [|done].
    by rewrite (lookup_weaken _ _ _ _ E Hs).
Qed.
