(** * P-Connect runs, the composite's own position (P_LF v2, stage 3, item 4)

    A τ step or a send of the composite at a projection ([cmove]) is 0 to
    2 events of each side. The sides' choices of world and interface
    after their τ steps and sends come from their policies, here two
    oracles; every other side event is an offer whose interface the Q
    clauses fix. The composite's choice is the one the side's choice gives
    ([comp_a], side a acting; [comp], either side). The run invariant
    [jinv] holds after the position. *)

From GV Require Import lockfree.OpenRun lockfree.CStep compat.Rename lockfree.CRen lockfree.CBack lockfree.CSplit
  lockfree.CCut lockfree.CMsg lockfree.CMsg2 lockfree.CJinv lockfree.OpenPolicy lockfree.CPm lockfree.CKc.

Local Ltac tss := timeout 20 set_solver.

(** ** Side records *)

(** One event of a side at one side position: a τ step at the side's
    choice, a send at the side's choice, another offer. *)
Inductive srec :=
  | RTau (ea : event) (q1 : config) (w : world) (Ψ1 : menv)
  | RSend (i : nat) (o : cend) (v : expr) (X : menv) (q1 : config) (Ψ1 : menv)
  | ROff (i : nat) (σ : slabel) (X : menv) (q1 : config) (Ψ1 : menv).

Definition rq (r : srec) : config := match r with RTau _ q1 _ _ | RSend _ _ _ _ q1 _ | ROff _ _ _ q1 _ => q1 end.
Definition rΨ (r : srec) : menv := match r with RTau _ _ _ Ψ1 | RSend _ _ _ _ _ Ψ1 | ROff _ _ _ _ Ψ1 => Ψ1 end.
(** The payload environment of a record (F2). *)
Definition rX (r : srec) : menv := match r with RTau _ _ _ _ => ∅ | RSend _ _ _ X _ _ | ROff _ _ X _ _ => X end.

Section recs.
  Context (κ : ctable) (N : fuel).
  Context (Ct : config → menv → event → config → world → menv → Prop)
    (Cs : config → menv → nat → cend → expr → menv → config → menv → Prop).

  Definition srec_ok (W : world) (q : config) (Ψ : menv) (r : srec) : Prop :=
    match r with
    | RTau ea q1 w Ψ1 => istep q ea q1 ∧ ev_tau ea ∧ ctau (Some N) q.1 ea Ψ Ψ1 ∧ wext W w ∧ Ct q Ψ ea q1 w Ψ1
    | RSend i o v X q1 Ψ1 => istep q (EvOffer i (SSend o v)) q1 ∧ ooffer_x κ N q.1 (SSend o v) Ψ W Ψ1 W ∅ X ∧ Cs q Ψ i o v X q1 Ψ1
    | ROff i σ X q1 Ψ1 => (∀ o v, σ ≠ SSend o v) ∧ soffer_x κ N q Ψ W i σ q1 Ψ1 W X
    end.

  (** A chain of side events at the world W from (q, Ψ) to (q2, Ψ2). *)
  Fixpoint schain (W : world) (q : config) (Ψ : menv) (rs : list srec) (q2 : config) (Ψ2 : menv) : Prop :=
    match rs with
    | [] => q2 = q ∧ Ψ2 = Ψ
    | r :: rs' => srec_ok W q Ψ r ∧ schain W (rq r) (rΨ r) rs' q2 Ψ2
    end.
End recs.

(** The composite's choice at its τ step or send. *)
Definition cchoice κ N (q : config) (ev : event) (Ψ : menv) (W w : world) (Ψ' : menv) : Prop :=
  (ev_tau ev ∧ ctau (Some N) q.1 ev Ψ Ψ' ∧ wext W w) ∨
  (∃ i o v, ev = EvOffer i (SSend o v) ∧ ooffer κ N q.1 (SSend o v) Ψ W Ψ' W ∅ ∧ w = W).

(** ** Small facts *)

Lemma istep_sync_lbl q i j σ q' : istep q (EvSync i j σ) q' →
  (∃ o v, σ = SSend o v) ∨ (∃ o, σ = SClose o) ∨ (∃ o b, σ = SSel o b).
Proof. inversion 1; subst; eauto. Qed.

Lemma ev_tau_evmap g ea : ev_tau (evmap g ea) ↔ ev_tau ea.
Proof. destruct ea; unfold ev_tau; simpl; done. Qed.

Lemma pm_close_shape κ N W Ψ T q i o q' :
  (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → istep q (EvOffer i (SClose o)) q' →
  ∃ S0 x fm, Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SEnd.
Proof.
  intros HP Hst.
  destruct (Pm_clauses κ (Some N) (onat 1) W Ψ T (erase q) ltac:(exact (onat_lt 0 1 ltac:(lia))) (HP (onat 1)) W (wext_refl _))
    as (_ & _ & _ & _ & _ & Hc & _).
  destruct (Hc q i o q' eq_refl Hst) as (S0 & x & fm & H1 & H2 & _). by exists S0, x, fm.
Qed.

Lemma ooffer_close κ N C Ψ W o S0 x fm :
  Ψ !! o = Some ((S0, x), fm) → unfoldS S0 = SEnd → ooffer κ N C (SClose o) Ψ W (delete o Ψ) W ∅.
Proof. intros H1 H2. split_and!; [done|done|]. by exists S0, x, fm. Qed.

Lemma ooffer_sel κ N C Ψ W o b S0 x fm S1 S2 :
  Ψ !! o = Some ((S0, x), fm) → unfoldS S0 = SPlus S1 S2 →
  ooffer κ N C (SSel o b) Ψ W (<[o := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2))]> Ψ) W ∅.
Proof. intros H1 H2. split_and!; [done|done|]. by exists S0, x, fm, S1, S2. Qed.

Lemma ooffer_bra κ N C Ψ W o b S0 x fm S1 S2 :
  Ψ !! o = Some ((S0, x), fm) → unfoldS S0 = SWith S1 S2 →
  ooffer κ N C (SBra o b) Ψ W (<[o := ((bsel b S1 S2, bra_pt x b), (fm.2, fm.2))]> Ψ) W ∅.
Proof. intros H1 H2. split_and!; [done|done|]. by exists S0, x, fm, S1, S2. Qed.

Lemma soffer_of κ N q Ψ W i σ q' Ψ' : istep q (EvOffer i σ) q' → ooffer κ N q.1 σ Ψ W Ψ' W ∅ →
  soffer κ N q Ψ W i σ q' Ψ' W.
Proof. intros H1 H2. exists q', ∅. by rewrite cfg_union_empty. Qed.

Lemma soffer_x_of κ N q Ψ W i σ q' Ψ' X : (∀ o v, σ ≠ SSend o v) → (∀ o v, σ ≠ SRecv o v) →
  istep q (EvOffer i σ) q' → ooffer κ N q.1 σ Ψ W Ψ' W ∅ → soffer_x κ N q Ψ W i σ q' Ψ' W X.
Proof. intros H0 H0' H1 H2. exists q', ∅. rewrite cfg_union_empty. split_and!; [done|done|]. by apply ooffer_x_other. Qed.

Lemma jinv_cut N Ψ ha hb Ψa Ψb qa qb q : jinv N Ψ ha hb Ψa Ψb qa qb q → ∃ Ψs, cutinv N ha hb Ψa Ψb Ψs qa qb q.
Proof. intros (Ψs & Hc & _). by exists Ψs. Qed.

Lemma kinj_ne h (Ψ : menv) o1 o2 : kinj h Ψ → o1 ∈ dom Ψ → o2 ∈ dom Ψ → o1 ≠ o2 → h o1 ≠ h o2.
Proof.
  intros Hk H1 H2 Hne E. apply elem_of_dom in H1 as [v1 H1]. apply elem_of_dom in H2 as [v2 H2].
  apply Hne. by apply (Hk o1 o2 v1 v2).
Qed.

(** The two ends of a link label in the composite names. *)
Lemma link_pair (g : cend → cend) a1 a2 o1 o2 : g a1 ≠ g a2 →
  set_map g ({[a1]} ∪ {[a2]} : gset cend) = ({[o1]} ∪ {[o2]} : gset cend) →
  (g a1 = o1 ∧ g a2 = o2) ∨ (g a1 = o2 ∧ g a2 = o1).
Proof.
  intros Hne E. rewrite set_map_union_L, !set_map_singleton_L in E.
  assert (g a1 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as H1 by (rewrite <-E; tss).
  assert (g a2 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as H2 by (rewrite <-E; tss).
  assert (o1 ∈ ({[g a1]} ∪ {[g a2]} : gset cend)) as H3 by (rewrite E; tss).
  assert (o2 ∈ ({[g a1]} ∪ {[g a2]} : gset cend)) as H4 by (rewrite E; tss).
  apply elem_of_union in H1 as [H1|H1]; apply elem_of_singleton in H1;
  apply elem_of_union in H2 as [H2|H2]; apply elem_of_singleton in H2; subst; try tauto.
  - exfalso. apply elem_of_union in H4 as [H4|H4]; apply elem_of_singleton in H4; congruence.
  - exfalso. apply elem_of_union in H3 as [H3|H3]; apply elem_of_singleton in H3; congruence.
Qed.

(** ** The composite's position, side a acting *)

(** The shape of the side records of one composite position: only the
    first record may be a τ step (alone, at the composite's world) or a
    send; the threads of the records are those of the composite event. *)
Definition rev_ev (r : srec) : event :=
  match r with RTau ea _ _ _ => ea | RSend i o v _ _ _ => EvOffer i (SSend o v) | ROff i σ _ _ _ => EvOffer i σ end.
Definition roff (r : srec) : Prop := match r with ROff _ _ _ _ _ => True | _ => False end.
Definition rwle (r : srec) (w : world) : Prop := match r with RTau _ _ w' _ => w' = w | _ => True end.
Definition cshape (w : world) (rs : list srec) : Prop :=
  Forall roff rs ∨ (∃ r, rs = [r] ∧ rwle r w) ∨ (∃ i o v X q1 Ψ1 rs', rs = RSend i o v X q1 Ψ1 :: rs' ∧ Forall roff rs').
Definition rparts (rs : list srec) : gset nat := foldr (λ r acc, ev_parts (rev_ev r) ∪ acc) ∅ rs.
Definition cshape2 (w : world) (ev : event) (ra rb : list srec) : Prop :=
  cshape w ra ∧ cshape w rb ∧ ev_parts ev = rparts ra ∪ rparts rb.

Lemma ev_parts_evmap g e : ev_parts (evmap g e) = ev_parts e.
Proof. by destruct e. Qed.

Lemma cshape2_sym w ev ra rb : cshape2 w ev ra rb → cshape2 w ev rb ra.
Proof. intros (H1 & H2 & H3). split_and!; [done|done|]. rewrite H3. apply union_comm_L. Qed.

Ltac cs_shape := first [ left; solve [repeat constructor] | right; left; eexists; split; [reflexivity|cbn; done]
  | right; right; do 7 eexists; split; [reflexivity|solve [repeat constructor]] ].
Ltac cs_tac := split_and!; [cs_shape|cs_shape|cbn [rparts foldr rev_ev]; rewrite ?ev_parts_evmap; set_solver].

(** ** F2: what one composite position does to the payload environments

    [cflow] records, for the run invariant of F2 (lockfree/CF2.v): the
    side records' subjects are subjects of the composite event
    ([csubj]); the post maps agree with the pre maps on the held ends
    off the subjects ([cag]); and either no record carries a message, or
    one of four message shapes with the payload environments related
    ([cfl1]): a send of a side to the outside (the composite's payload
    environment is the side's, renamed), a message across the cut (the
    receiver reads the sender's), a message on a fused pair (the side
    reads its own), a receive of a side from the outside (the side reads
    the composite's). *)
Definition rnomsg (r : srec) : Prop :=
  match r with
  | RTau ea _ _ _ => ev_tau ea
  | RSend _ _ _ _ _ _ => False
  | ROff _ σ _ _ _ => (∀ o w, σ ≠ SRecv o w) ∧ (∀ o w, σ ≠ SSend o w)
  end.
Definition csubj (h : cend → cend) (rs : list srec) (ev : event) : Prop :=
  ∀ r, r ∈ rs → set_map (gch h) (ev_subj (rev_ev r)) ⊆ ev_subj ev.
Definition cag (h h' : cend → cend) (q : config) (Ψ : menv) (ev : event) : Prop :=
  ∀ y, (y ∈ dom Ψ ∨ ech y ∈ q.1) → ech (h y) ∉ ev_subj ev → h' y = h y.
Definition cfl1 (ev : event) (X : menv) (ha ha' hb' : cend → cend) (ra rb : list srec) : Prop :=
  (∃ i o w Xs q1 Ψ1, ra = [RSend i o w Xs q1 Ψ1] ∧ rb = [] ∧ ev = EvOffer i (SSend (ha' o) (emap ha' w)) ∧ X = mren ha Xs) ∨
  (∃ i o w Xs q1 Ψ1 j ob wb Xr q2 Ψ2, ra = [RSend i o w Xs q1 Ψ1] ∧ rb = [ROff j (SRecv ob wb) Xr q2 Ψ2] ∧
     (∃ i' j' σ', ev = EvSync i' j' σ') ∧ ∀ u en, Xs !! u = Some en → ∃ y, hb' y = ha u ∧ Xr !! y = Some en) ∨
  (∃ i o w Xs q1 Ψ1 j ob wb Xr q2 Ψ2, ra = RSend i o w Xs q1 Ψ1 :: ROff j (SRecv ob wb) Xr q2 Ψ2 :: [] ∧ rb = [] ∧
     (∃ i' j' σ', ev = EvSync i' j' σ') ∧ ∀ u en, Xs !! u = Some en → ∃ y, ha' y = ha u ∧ Xr !! y = Some en) ∨
  (∃ i o w Xr q1 Ψ1, ra = [ROff i (SRecv o w) Xr q1 Ψ1] ∧ rb = [] ∧ (∃ i' o' w', ev = EvOffer i' (SRecv o' w')) ∧
     (∀ u en, Xr !! u = Some en → X !! ha' u = Some en) ∧ (∀ e en, X !! e = Some en → ∃ u, ha' u = e ∧ Xr !! u = Some en)).
Definition cflow (ev : event) (X : menv) (ha hb ha' hb' : cend → cend) (qa : config) (Ψa : menv) (qb : config) (Ψb : menv)
    (ra rb : list srec) : Prop :=
  csubj ha' ra ev ∧ csubj hb' rb ev ∧ cag ha ha' qa Ψa ev ∧ cag hb hb' qb Ψb ev ∧
  ((Forall rnomsg ra ∧ Forall rnomsg rb ∧ (∀ i o w, ev ≠ EvOffer i (SRecv o w)) ∧ (∀ i o w, ev ≠ EvOffer i (SSend o w))) ∨
   cfl1 ev X ha ha' hb' ra rb ∨ cfl1 ev X hb hb' ha' rb ra).

Lemma cfl1_tau ev X X' ha ha' hb' ra rb : ev_tau ev → cfl1 ev X' ha ha' hb' ra rb → cfl1 ev X ha ha' hb' ra rb.
Proof.
  intros Hτ [(i & o & w & Xs & q1 & Ψ1 & _ & _ & -> & _)|[H|[H|(i & o & w & Xr & q1 & Ψ1 & _ & _ & (i' & o' & w' & ->) & _)]]];
    [by inversion Hτ|by right; left|by right; right; left|by inversion Hτ].
Qed.

Lemma cflow_tau ev X X' ha hb ha' hb' qa Ψa qb Ψb ra rb : ev_tau ev →
  cflow ev X' ha hb ha' hb' qa Ψa qb Ψb ra rb → cflow ev X ha hb ha' hb' qa Ψa qb Ψb ra rb.
Proof.
  intros Hτ (H1 & H2 & H3 & H4 & H5). split_and!; [done..|].
  destruct H5 as [H|[H|H]]; [by left|right; left; by eapply cfl1_tau|right; right; by eapply cfl1_tau].
Qed.

Lemma cflow_sym ev X ha hb ha' hb' qa Ψa qb Ψb ra rb :
  cflow ev X ha hb ha' hb' qa Ψa qb Ψb ra rb → cflow ev X hb ha hb' ha' qb Ψb qa Ψa rb ra.
Proof. intros (H1 & H2 & H3 & H4 & H5). split_and!; [done..|]. destruct H5 as [(A & B & C & D)|[A|A]]; [by left|by right; right|by right; left]. Qed.

Lemma smap_norecv g σ : (∀ o v, σ ≠ SRecv o v) → ∀ o v, smap g σ ≠ SRecv o v.
Proof. intros H o v E. destruct σ as [o' v'|o' v'| | | |]; simpl in E; try discriminate. by apply (H o' v'). Qed.

Lemma subjs_smap g σ : dcomm g → subjs (smap g σ) = set_map (gch g) (subjs σ).
Proof.
  intros Hg. destruct σ as [o v|o v|o|o b|o b|os]; simpl; try (by rewrite set_map_singleton_L, (ech_gch g o Hg)).
  apply set_eq. intros c. split.
  - intros (o' & -> & Ho')%elem_of_map. apply elem_of_map in Ho' as (o & -> & Ho).
    rewrite (ech_gch g o Hg). apply elem_of_map_2. by apply elem_of_map_2.
  - intros (c' & -> & Hc')%elem_of_map. apply elem_of_map in Hc' as (o & -> & Ho).
    rewrite <-(ech_gch g o Hg). apply elem_of_map_2. by apply elem_of_map_2.
Qed.

Lemma ev_subj_evmap g ea : dcomm g → ev_subj (evmap g ea) = set_map (gch g) (ev_subj ea).
Proof.
  intros Hg. destruct ea as [i α k|i j σ|i σ]; simpl; [|by apply subjs_smap|by apply subjs_smap].
  destruct α; simpl; try (by rewrite set_map_empty). by apply subjs_smap.
Qed.

Lemma csubj_nil h ev : csubj h [] ev.
Proof. intros r Hr. by apply elem_of_nil in Hr. Qed.

Lemma csubj_cons h r rs ev : set_map (gch h) (ev_subj (rev_ev r)) ⊆ ev_subj ev → csubj h rs ev → csubj h (r :: rs) ev.
Proof. intros H1 H2 r' [->|Hr]%elem_of_cons; [done|by apply H2]. Qed.

Lemma csubj_evmap h r : dcomm h → csubj h [r] (evmap h (rev_ev r)).
Proof. intros Hh. apply csubj_cons; [|apply csubj_nil]. by rewrite ev_subj_evmap. Qed.

Lemma cag_of h h' q Ψ ev : (∀ o, ech o ∈ q.1 ∪ chans_of (mproj Ψ) → h' o = h o) → cag h h' q Ψ ev.
Proof.
  intros H y Hy _. apply H. destruct Hy as [Hy|Hy]; [apply elem_of_union_r, chans_mproj, Hy|by apply elem_of_union_l].
Qed.

Lemma cag_refl h q Ψ ev : cag h h q Ψ ev.
Proof. by intros y _ _. Qed.

Lemma xsend_dom κ N C o w Ψ W Ψ' X : ooffer_x κ N C (SSend o w) Ψ W Ψ' W ∅ X → dom X = fends w.
Proof.
  intros (_ & _ & S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψe & _ & _ & _ & _ & _ & _ & _ & _ & _ & HV & _).
  apply (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))).
Qed.

(** The payload ends of a send are held: interface ends or ends of
    restricted channels. *)
Lemma xsend_held κ N C o w Ψ W Ψ' X u : ooffer_x κ N C (SSend o w) Ψ W Ψ' W ∅ X → u ∈ dom X → u ∈ dom Ψ ∨ ech u ∈ C.
Proof.
  intros Ho Hu. rewrite (xsend_dom _ _ _ _ _ _ _ _ _ Ho) in Hu.
  destruct (send_fends κ N C o w Ψ W Ψ' u (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ Ho) Hu) as [[? _]|?]; tauto.
Qed.

Lemma xsend_subj κ N C o w Ψ W Ψ' X : ooffer_x κ N C (SSend o w) Ψ W Ψ' W ∅ X → o ∈ dom Ψ.
Proof. intros (_ & _ & S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψe & H & _). by eapply elem_of_dom_2. Qed.

Lemma gch_csub_comp o1 o2 g c : dcomm g → gch (csub o1 o2 ∘ g) c = if decide (gch g c = ech o1) then ech o2 else gch g c.
Proof. intros Hg. rewrite <-gch_compose by apply csub_dcomm_all. apply gch_csub. Qed.

Section comp.
  Context (κ : ctable) (N : fuel) (Ta Tb : ty).
  Context (Cta Ctb : config → menv → event → config → world → menv → Prop)
    (Csa Csb : config → menv → nat → cend → expr → menv → config → menv → Prop).

  Definition comp_concl W Ψ ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' ev : Prop :=
    ∃ w Ψ' Ψa' Ψb' ra rb Za Zb X',
      cshape2 w ev ra rb ∧
      cchoice κ N q ev Ψ W w Ψ' ∧
      schain κ N Cta Csa W qa Ψa ra (qa'.1 ∪ Za, qa'.2) Ψa' ∧
      schain κ N Ctb Csb W qb Ψb rb (qb'.1 ∪ Zb, qb'.2) Ψb' ∧
      jinvk N Ψ' ha' hb' Ψa' Ψb' (qa'.1 ∪ Za, qa'.2) (qb'.1 ∪ Zb, qb'.2) q' ∧
      cflow ev X' ha hb ha' hb' qa Ψa qb Ψb ra rb ∧
      (∀ i o v, ev = EvOffer i (SSend o v) → ooffer_x κ N q.1 (SSend o v) Ψ W Ψ' W ∅ X' ∧
         ∀ e en, e ∉ dom Ψ → Ψ' !! e = Some en → cU ha' hb' Ψa' Ψb' !! e = Some en).

  (** The side policy of side a after a τ step and after a send. *)
  Definition otau W Ψa qa : Prop := ∀ ea qa1, istep qa ea qa1 → ev_tau ea → qa1.1 ## chans_of (mproj Ψa) →
      ∃ w Ψa1, ctau (Some N) qa.1 ea Ψa Ψa1 ∧ wext W w ∧ Cta qa Ψa ea qa1 w Ψa1.
  Definition osend W Ψa qa : Prop := ∀ i o v qa1, istep qa (EvOffer i (SSend o v)) qa1 →
      ∃ Ψa1 X, ooffer_x κ N qa.1 (SSend o v) Ψa W Ψa1 W ∅ X ∧ (∀ n, Pm κ (Some N) n W Ψa1 Ta (erase qa1)) ∧
        Csa qa Ψa i o v X qa1 Ψa1.

  Theorem comp_a W Ψ ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' ev :
    jinvk N Ψ ha hb Ψa Ψb qa qb q →
    (∀ n, Pm κ (Some N) n W Ψa Ta (erase qa)) → (∀ n, Pm κ (Some N) n W Ψb Tb (erase qb)) →
    csplit ha' hb' qa' qb' q' → istep q ev q' →
    otau W Ψa qa → osend W Ψa qa →
    cmove (chans_of (mproj Ψa)) (chans_of (mproj Ψb)) ha hb ha' hb' qa qb qa' qb' ev →
    (ev_tau ev ∧ q'.1 ## chans_of (mproj Ψ)) ∨ (∃ i o v, ev = EvOffer i (SSend o v)) →
    comp_concl W Ψ ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' ev.
  Proof.
    intros [HJ Hk] HPa HPb Hcs' Hst Ota Osa Hm Hkind.
    assert (dcomm ha') as Hha' by (by destruct Hcs' as (H & _)).
    assert (dcomm hb') as Hhb' by (by destruct Hcs' as (_ & H & _)).
    pose proof HJ as (Ψs0 & Hc0 & Hcs0 & Hle0).
    assert (dcomm ha) as Hha by (by destruct Hcs0 as (H & _)).
    destruct Hm as [ea Hsta Hev Ehb Eqb Hag Hagl Hagb Hrx
                   |i j σ1 σ2 qm g Hev Hs1 Hs2 Hσ2 Hag1 Hag2 Hagw Hshape Ehb Eqb Hg
                   |i j σ σa σb Hev Hsa Hsb Eσa Eσb Haga Hagb Hrxa Hrxb
                   |i o1 o2 ea g Hev Hsa Hag Hagl Eha' Ehb' Eqb Ho1a Ho1b Hor Hg].
    - (* MLoc *)
      subst qb'. destruct Hkind as [[Hτ Hfr]|(i & o & v & Eo)].
      + subst ev. apply ev_tau_evmap in Hτ as Hτa.
        pose proof (jinv_evnew _ _ _ _ _ _ _ _ _ _ _ HJ Hst Hfr) as Hn.
        assert (qa'.1 ## chans_of (mproj Ψa)) as Hfa.
        { apply (side_new_fresh N Ψ ha hb ha' Ψa Ψb qa qb q qa' ea HJ Hsta Hag). tss. }
        destruct (Ota ea qa' Hsta Hτa Hfa) as (w & Ψa1 & Hct & Hw & HC).
        destruct (jinv_tau_a N Ψ ha hb ha' hb' Ψa Ψa1 Ψb qa qb q qa' q' ea HJ Hcs' Hha' Hsta Hτa Hag Hagb Hst Hfr Hct)
          as (Ψ' & Hct' & HJ').
        pose proof HJ' as (Ψs1 & Hc1 & _ & _).
        pose proof (kc_tau_a N ha hb ha' hb' Ψa Ψa1 Ψb Ψs0 Ψs1 qa qb q qa' q' ea Hc0 Hc1 Hha' Hsta Hag Hagb Hst (ctau_dom _ _ _ _ _ Hct) Hk) as HK'.
        exists w, Ψ', Ψa1, Ψb, [RTau ea qa' w Ψa1], [], ∅, ∅, ∅. split_and!; [cs_tac|..].
        * left. split_and!; [by apply ev_tau_evmap|done|done].
        * cbn [schain srec_ok rq rΨ]. split_and!; try done. by rewrite cfg_union_empty.
        * cbn [schain srec_ok rq rΨ]. by rewrite cfg_union_empty.
        * rewrite !cfg_union_empty. by split.
        * split_and!; [by apply (csubj_evmap _ (RTau ea qa' w Ψa1))|apply csubj_nil|by apply cag_of|by apply cag_of|].
          left. split_and!; [constructor; [exact Hτa|constructor]|constructor|intros ? ? ? E; rewrite E in Hτ; inversion Hτ|intros ? ? ? E; rewrite E in Hτ; inversion Hτ].
        * intros i o v E. exfalso. rewrite E in Hτ. inversion Hτ.
      + subst ev. destruct (evmap_offer_inv _ _ _ _ Eo) as (σa & -> & Eσ).
        assert (hb' = hb) as Ehb' by (apply Ehb; intros ? ? ? ? [=]). subst hb'.
        pose proof (Hagl ltac:(intros ? ? ? ? [=])) as Hag'. clear Hagl. rename Hag' into Hagl.
        destruct σa as [oa wa| | | | |]; simpl in Eσ; try discriminate. injection Eσ as -> ->.
        destruct (Osa i oa wa qa' Hsta) as (Ψa1 & Xs & HoX & _ & HC).
        pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoX) as Ho.
        destruct (jinv_send_out_a_x κ N Ψ W ha hb ha' Ψa Ψa1 Ψb qa qb q qa' q' i oa wa Xs HJ Hcs' Hha' Hsta Hagl HoX Hst)
          as (Ψ' & Ho'X & HJ' & Hjn).
        pose proof HJ' as (Ψs1 & Hc1 & _ & _).
        pose proof (kc_send_out_a κ N ha hb ha' Ψa Ψa1 Ψb Ψs0 Ψs1 W qa qb q qa' q' i oa wa Hc0 Hc1 Hha' Hsta Hagl Ho Hst Hk) as HK'.
        assert (mren ha' Xs = mren ha Xs) as EX.
        { apply gren_ext. intros u Hu. apply Hag. destruct (xsend_held _ _ _ _ _ _ _ _ _ _ HoX Hu) as [Hu'|Hu'].
          - apply elem_of_union_r, chans_mproj, Hu'.
          - by apply elem_of_union_l. }
        exists W, Ψ', Ψa1, Ψb, [RSend i oa wa Xs qa' Ψa1], [], ∅, ∅, (mren ha' Xs). split_and!; [cs_tac|..].
        * right. exists i, (ha' oa), (emap ha' wa). split_and!; [done| |done]. by eapply ooffer_x_ooffer.
        * cbn [schain srec_ok rq rΨ]. split_and!; try done. by rewrite cfg_union_empty.
        * cbn [schain srec_ok rq rΨ]. by rewrite cfg_union_empty.
        * rewrite !cfg_union_empty. by split.
        * split_and!; [by apply (csubj_evmap _ (RSend i oa wa Xs qa' Ψa1))|apply csubj_nil|by apply cag_of|apply cag_refl|].
          right. left. left. exists i, oa, wa, Xs, qa', Ψa1. split_and!; [done|done|done|exact EX].
        * intros i' o v [= <- <- <-]. split; [done|]. intros e en H1 H2. by apply Hjn.
    - (* MTwo *)
      subst hb' qb' ev.
      assert (ctau (Some N) q.1 (EvSync i j (smap g σ1)) Ψ Ψ ∧ wext W W) as Hcc by (split; [apply ctau_sync|apply wext_refl]).
      assert (cag ha ha' qa Ψa (EvSync i j (smap g σ1))) as Hcg.
      { intros y Hy _. assert (g y = ha y) as Eg.
        { apply Hag1. destruct Hy as [Hy|Hy]; [apply elem_of_union_r, chans_mproj, Hy|by apply elem_of_union_l, live_l]. }
        rewrite <-Eg. destruct Hy as [Hy|Hy]; [apply Hag2; apply elem_of_union_r, chans_mproj, Hy|].
        destruct (decide (ech y ∈ sentc σ1)) as [Hf|Hf].
        - destruct σ1 as [o v| | | | |]; simpl in Hf; try (by apply elem_of_empty in Hf). by apply (Hagw o v eq_refl).
        - apply Hag2. apply elem_of_union_l, live_l. rewrite (proj1 (CMsg.offer_C_eq _ _ _ _ Hs1)). tss. }
      destruct (istep_sync_lbl _ _ _ _ _ Hst) as [(o & v & Eo)|[(o & Eo)|(o & b & Eo)]];
        destruct σ1 as [oa wa|oa wa|oa|oa b1|oa b1|os]; simpl in Eo; try discriminate.
      + (* a message on a fused pair *)
        injection Eo as <- <-.
        destruct σ2 as [|ob wb| | | |]; simpl in Hσ2; try discriminate.
        pose proof Hσ2 as Hsm. injection Hσ2 as Eob Ew.
        destruct (Osa i oa wa qm Hs1) as (Ψm & Xs & HoX & HPm & HC).
        pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoX) as Ho.
        destruct (pm_recv_shape κ N W Ψm Ta qm j ob wb qa' HPm Hs2) as (S0' & x' & fm' & m' & T0' & S' & Hob & HS).
        destruct (Hshape oa wa ob wb eq_refl eq_refl) as [HA HB].
        destruct (jinv_two_msg_x κ N Ψ W ha hb g ha' Ψa Ψb Ψm qa qb q qm qa' q' i j oa ob wa wb S0' x' fm' m' T0' S' Xs
          HJ Hcs' Hg Hha' Hs1 Hs2 Hsm Hag1 Hag2 (Hagw oa wa eq_refl) HA HB HoX Hob HS Hst) as (Ψa' & Ka & Xr & HoaX & HJ' & Hfl).
        pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoaX) as Hoa.
        pose proof HJ' as (Ψs1 & Hc1 & _ & _).
        pose proof (kc_two_msg κ N ha hb g ha' Ψa Ψb Ψm Ψa' Ψs0 Ψs1 W Ka qa qb q qm qa' q' i j oa ob wa wb Hc0 Hcs0 Hc1 Hg Hha' Hs1 Hs2 Ew Hag1 Hag2 (Hagw oa wa eq_refl) HB Ho Hoa Hst Hk) as HK'.
        assert (ha' oa = g oa) as Eoa by (apply Hag2, elem_of_union_r, chans_mproj; exact (xsend_subj _ _ _ _ _ _ _ _ _ HoX)).
        exists W, Ψ, Ψa', Ψb, (RSend i oa wa Xs qm Ψm :: ROff j (SRecv ob wb) Xr (qa'.1 ∪ Ka, qa'.2) Ψa' :: []), [], Ka, ∅, ∅.
        split_and!; [cs_tac|..].
        * by left.
        * cbn [schain srec_ok rq rΨ]. split_and!; try done; try (intros ? ? ?; discriminate); by exists qa', Ka.
        * cbn [schain srec_ok rq rΨ]. by rewrite cfg_union_empty.
        * rewrite cfg_union_empty. by split.
        * split_and!; [|apply csubj_nil|done|apply cag_refl|].
          -- apply csubj_cons; [|apply csubj_cons; [|apply csubj_nil]].
             ++ cbn [rev_ev ev_subj subjs smap]. by rewrite set_map_singleton_L, <-(ech_gch _ _ Hha'), Eoa.
             ++ cbn [rev_ev ev_subj subjs smap]. by rewrite set_map_singleton_L, <-(ech_gch _ _ Hha'), Eob, ech_edual.
          -- right. left. right. right. left. exists i, oa, wa, Xs, qm, Ψm, j, ob, wb, Xr, (qa'.1 ∪ Ka, qa'.2), Ψa'.
             split_and!; [done|done|by eexists _, _, _|]. intros u en Hu. destruct (Hfl u en Hu) as (y & Ey & Hy). exists y. split; [|done].
             rewrite Ey. apply Hag1. destruct (xsend_held _ _ _ _ _ _ _ _ _ _ HoX (elem_of_dom_2 _ _ _ Hu)) as [Hu'|Hu'].
             ++ apply elem_of_union_r, chans_mproj, Hu'.
             ++ by apply elem_of_union_l, live_l.
        * intros ? ? ? [=].
      + (* a close on a fused pair *)
        destruct σ2 as [| |ob| | |]; simpl in Hσ2; try discriminate. injection Hσ2 as Eob.
        destruct (pm_close_shape κ N W Ψa Ta qa i oa qm HPa Hs1) as (S0 & x & fm & Hoa & HSa).
        pose proof (ooffer_close κ N qa.1 Ψa W oa S0 x fm Hoa HSa) as Hoo.
        pose proof (pm_after_offer κ N Ta W Ψa qa i (SClose oa) qm (delete oa Ψa) W ∅ HPa Hs1 Hoo
          ltac:(intros ? ? ?; discriminate)) as HPm. rewrite cfg_union_empty in HPm.
        destruct (pm_close_shape κ N W (delete oa Ψa) Ta qm j ob qa' HPm Hs2) as (S0' & x' & fm' & Hob & HSb).
        apply lookup_delete_Some in Hob as [Hne Hob].
        pose proof (jinv_two_close N Ψ ha hb g ha' Ψa Ψb qa qb q qm qa' q' i j oa ob HJ Hcs' Hs1 Hs2 Hag1 Hag2 Eob
          ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2) Hst) as HJ'.
        pose proof HJ' as (Ψs1 & Hc1 & _ & _).
        pose proof (kc_two_close N ha hb g ha' Ψa Ψb Ψs0 Ψs1 qa qb q qm qa' q' i j oa ob Hc0 Hc1 Hs1 Hs2 Hag1 Hag2 Eob ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2) Hst Hk) as HK'.
        assert (ha' oa = g oa) as Eoa by (apply Hag2, elem_of_union_r, chans_mproj; by eapply elem_of_dom_2).
        exists W, Ψ, (delete ob (delete oa Ψa)), Ψb,
          (ROff i (SClose oa) ∅ qm (delete oa Ψa) :: ROff j (SClose ob) ∅ qa' (delete ob (delete oa Ψa)) :: []), [], ∅, ∅, ∅.
        split_and!; [cs_tac|..].
        * by left.
        * cbn [schain srec_ok rq rΨ]. split_and!; try (intros ? ? ?; discriminate).
          -- apply soffer_x_of; [intros ? ? ?; discriminate|intros ? ? ?; discriminate|done|done].
          -- apply soffer_x_of; [intros ? ? ?; discriminate|intros ? ? ?; discriminate|done|].
             apply (ooffer_close _ _ _ _ _ _ S0' x' fm'); [by rewrite lookup_delete_ne|done].
          -- by rewrite cfg_union_empty.
          -- done.
        * cbn [schain srec_ok rq rΨ]. by rewrite cfg_union_empty.
        * rewrite !cfg_union_empty. by split.
        * split_and!; [|apply csubj_nil|done|apply cag_refl|].
          -- apply csubj_cons; [|apply csubj_cons; [|apply csubj_nil]].
             ++ cbn [rev_ev ev_subj subjs smap]. by rewrite set_map_singleton_L, <-(ech_gch _ _ Hha'), Eoa.
             ++ cbn [rev_ev ev_subj subjs smap]. by rewrite set_map_singleton_L, <-(ech_gch _ _ Hha'), Eob, ech_edual.
          -- left. split_and!; [repeat constructor; intros ? ? ?; discriminate|repeat constructor; intros ? ? ?; discriminate|intros ? ? ? ?; discriminate|intros ? ? ? ?; discriminate].
        * intros ? ? ? [=].
      + (* a select on a fused pair *)
        destruct σ2 as [| | | |ob b2|]; simpl in Hσ2; try discriminate. injection Hσ2 as Eob ->.
        destruct (pm_sel_shape κ N W Ψa Ta qa i oa b1 qm HPa Hs1) as (S0 & x & fm & S1 & S2 & Hoa & HSa).
        pose proof (ooffer_sel κ N qa.1 Ψa W oa b1 S0 x fm S1 S2 Hoa HSa) as Hoo.
        pose proof (pm_after_offer κ N Ta W Ψa qa i (SSel oa b1) qm _ W ∅ HPa Hs1 Hoo
          ltac:(intros ? ? ?; discriminate)) as HPm. rewrite cfg_union_empty in HPm.
        destruct (pm_bra_shape κ N W _ Ta qm j ob b1 qa' HPm Hs2) as (S0' & x' & fm' & S1' & S2' & Hob & HSb).
        assert (ob ≠ oa) as Hne.
        { intros ->. assert (ha' oa = g oa) as E.
          { apply Hag2. apply elem_of_union_r, chans_mproj. by eapply elem_of_dom_2. }
          rewrite E in Eob. by apply (edual_ne (g oa)). }
        rewrite lookup_insert_ne in Hob by done.
        pose proof (jinv_two_choice N Ψ ha hb g ha' Ψa Ψb qa qb q qm qa' q' i j oa ob b1 S0 x fm S1 S2 S0' x' fm' S1' S2'
          HJ Hcs' Hs1 Hs2 Hag1 Hag2 Eob Hoa HSa Hob HSb Hst) as HJ'.
        pose proof HJ' as (Ψs1 & Hc1 & _ & _).
        pose proof (kc_two_choice N ha hb g ha' Ψa Ψb Ψs0 Ψs1 qa qb q qm qa' q' i j oa ob b1 _ _ Hc0 Hc1 Hs1 Hs2 Hag1 Hag2 Hst Hk) as HK'.
        assert (ha' oa = g oa) as Eoa by (apply Hag2, elem_of_union_r, chans_mproj; by eapply elem_of_dom_2).
        eexists W, Ψ, _, Ψb, (ROff i (SSel oa b1) ∅ qm _ :: ROff j (SBra ob b1) ∅ qa' _ :: []), [], ∅, ∅, ∅.
        split_and!; [cs_tac|..].
        * by left.
        * cbn [schain srec_ok rq rΨ]. split_and!; try (intros ? ? ?; discriminate).
          -- apply soffer_x_of; [intros ? ? ?; discriminate|intros ? ? ?; discriminate|done|done].
          -- apply soffer_x_of; [intros ? ? ?; discriminate|intros ? ? ?; discriminate|done|].
             apply (ooffer_bra _ _ _ _ _ _ _ S0' x' fm'); [by rewrite lookup_insert_ne|done].
          -- by rewrite cfg_union_empty.
          -- done.
        * cbn [schain srec_ok rq rΨ]. by rewrite cfg_union_empty.
        * rewrite !cfg_union_empty. by split.
        * split_and!; [|apply csubj_nil|done|apply cag_refl|].
          -- apply csubj_cons; [|apply csubj_cons; [|apply csubj_nil]].
             ++ cbn [rev_ev ev_subj subjs smap]. by rewrite set_map_singleton_L, <-(ech_gch _ _ Hha'), Eoa.
             ++ cbn [rev_ev ev_subj subjs smap]. by rewrite set_map_singleton_L, <-(ech_gch _ _ Hha'), Eob, ech_edual.
          -- left. split_and!; [repeat constructor; intros ? ? ?; discriminate|repeat constructor; intros ? ? ?; discriminate|intros ? ? ? ?; discriminate|intros ? ? ? ?; discriminate].
        * intros ? ? ? [=].
    - (* MCross *)
      subst ev.
      assert (ctau (Some N) q.1 (EvSync i j σ) Ψ Ψ ∧ wext W W) as Hcc by (split; [apply ctau_sync|apply wext_refl]).
      assert (cag ha ha' qa Ψa (EvSync i j σ) ∧ cag hb hb' qb Ψb (EvSync i j σ)) as [Hcga Hcgb].
      { split; apply cag_of; intros o Ho; [apply Haga|apply Hagb];
          (apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_union_l, live_l, Ho|by apply elem_of_union_r]). }
      destruct (istep_sync_lbl _ _ _ _ _ Hst) as [(o & v & ->)|[(o & ->)|(o & b & ->)]];
        destruct σa as [oa wa|oa wa|oa|oa b1|oa b1|os]; simpl in Eσa; try discriminate.
      + (* a message across the cut *)
        injection Eσa as <- <-.
        destruct σb as [|ob wb| | | |]; simpl in Eσb; try discriminate.
        assert (smap hb' (SRecv ob wb) = sdual_lbl (smap ha' (SSend oa wa))) as Hsm by exact Eσb.
        destruct (Osa i oa wa qa' Hsa) as (Ψa1 & Xa & HoX & _ & HC).
        pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoX) as Ho.
        destruct (pm_recv_shape κ N W Ψb Tb qb j ob wb qb' HPb Hsb) as (S0' & x' & fm' & m' & T0' & S' & Hob & HS).
        destruct (jinv_cross_msg_x κ N Ψ W ha hb ha' hb' Ψa Ψb Ψa1 qa qb q qa' qb' q' i j oa ob wa wb S0' x' fm' m' T0' S' Xa
          HJ Hcs' Hha' Hhb' Hsa Hsb Haga Hagb Hsm Hrxb HoX Hob HS Hst) as (Ψb' & Kb & Xb & HobX & HJ' & Hfl).
        pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HobX) as Hob'.
        pose proof HJ' as (Ψs1 & Hc1 & _ & _).
        pose proof Hsm as Hsm2. simpl in Hsm2. injection Hsm2 as Eob Ew'.
        pose proof (kc_cross_msg κ N ha hb ha' hb' Ψa Ψb Ψa1 Ψb' Ψs0 Ψs1 W Kb qa qb q qa' qb' q' i j oa ob wa wb Hc0 Hcs0 Hc1 Hha' Hhb' Hsa Hsb Haga Hagb Ew' (proj1 (Hrxb j ob wb eq_refl)) Ho Hob' Hst Hk) as HK'.
        exists W, Ψ, Ψa1, Ψb', [RSend i oa wa Xa qa' Ψa1], [ROff j (SRecv ob wb) Xb (qb'.1 ∪ Kb, qb'.2) Ψb'], ∅, Kb, ∅.
        split_and!; [cs_tac|..].
        * by left.
        * cbn [schain srec_ok rq rΨ]. split_and!; try done. by rewrite cfg_union_empty.
        * cbn [schain srec_ok rq rΨ]. split_and!; try done; try (intros ? ? ?; discriminate); by exists qb', Kb.
        * rewrite cfg_union_empty. by split.
        * split_and!; [| |done|done|].
          -- apply csubj_cons; [|apply csubj_nil]. cbn [rev_ev ev_subj subjs smap].
             by rewrite set_map_singleton_L, <-(ech_gch _ _ Hha').
          -- apply csubj_cons; [|apply csubj_nil]. cbn [rev_ev ev_subj subjs smap].
             by rewrite set_map_singleton_L, <-(ech_gch _ _ Hhb'), Eob, ech_edual.
          -- right. left. right. left. exists i, oa, wa, Xa, qa', Ψa1, j, ob, wb, Xb, (qb'.1 ∪ Kb, qb'.2), Ψb'.
             split_and!; [done|done|by eexists _, _, _|]. intros u en Hu. destruct (Hfl u en Hu) as (y & Ey & Hy). exists y. split; [|done].
             rewrite Ey. apply Haga. destruct (xsend_held _ _ _ _ _ _ _ _ _ _ HoX (elem_of_dom_2 _ _ _ Hu)) as [Hu'|Hu'].
             ++ apply elem_of_union_r, chans_mproj, Hu'.
             ++ by apply elem_of_union_l, live_l.
        * intros ? ? ? [=].
      + (* a close across the cut *)
        injection Eσa as <-.
        destruct σb as [| |ob| | |]; simpl in Eσb; try discriminate. injection Eσb as Eob.
        destruct (pm_close_shape κ N W Ψa Ta qa i oa qa' HPa Hsa) as (S0 & x & fm & Hoa & HSa).
        destruct (pm_close_shape κ N W Ψb Tb qb j ob qb' HPb Hsb) as (S0' & x' & fm' & Hob & HSb).
        pose proof (jinv_cross_close N Ψ ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' i j oa ob HJ Hcs' Hsa Hsb Haga Hagb Eob
          ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2) Hst) as HJ'.
        pose proof HJ' as (Ψs1 & Hc1 & _ & _).
        pose proof (kc_cross_close N ha hb ha' hb' Ψa Ψb Ψs0 Ψs1 qa qb q qa' qb' q' i j oa ob Hc0 Hc1 Hsa Hsb Haga Hagb Eob ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2) Hst Hk) as HK'.
        exists W, Ψ, (delete oa Ψa), (delete ob Ψb), [ROff i (SClose oa) ∅ qa' (delete oa Ψa)],
          [ROff j (SClose ob) ∅ qb' (delete ob Ψb)], ∅, ∅, ∅.
        split_and!; [cs_tac|..].
        * by left.
        * cbn [schain srec_ok rq rΨ]. split_and!; try (intros ? ? ?; discriminate).
          -- apply soffer_x_of; [intros ? ? ?; discriminate|intros ? ? ?; discriminate|done|].
             by apply (ooffer_close _ _ _ _ _ _ S0 x fm).
          -- by rewrite cfg_union_empty.
          -- done.
        * cbn [schain srec_ok rq rΨ]. split_and!; try (intros ? ? ?; discriminate).
          -- apply soffer_x_of; [intros ? ? ?; discriminate|intros ? ? ?; discriminate|done|].
             by apply (ooffer_close _ _ _ _ _ _ S0' x' fm').
          -- by rewrite cfg_union_empty.
          -- done.
        * rewrite !cfg_union_empty. by split.
        * split_and!; [| |done|done|].
          -- apply csubj_cons; [|apply csubj_nil]. cbn [rev_ev ev_subj subjs smap].
             by rewrite set_map_singleton_L, <-(ech_gch _ _ Hha').
          -- apply csubj_cons; [|apply csubj_nil]. cbn [rev_ev ev_subj subjs smap].
             by rewrite set_map_singleton_L, <-(ech_gch _ _ Hhb'), Eob, ech_edual.
          -- left. split_and!; [repeat constructor; intros ? ? ?; discriminate|repeat constructor; intros ? ? ?; discriminate|intros ? ? ? ?; discriminate|intros ? ? ? ?; discriminate].
        * intros ? ? ? [=].
      + (* a select across the cut *)
        injection Eσa as <- <-.
        destruct σb as [| | | |ob b2|]; simpl in Eσb; try discriminate. injection Eσb as Eob ->.
        destruct (pm_sel_shape κ N W Ψa Ta qa i oa b1 qa' HPa Hsa) as (S0 & x & fm & S1 & S2 & Hoa & HSa).
        destruct (pm_bra_shape κ N W Ψb Tb qb j ob b1 qb' HPb Hsb) as (S0' & x' & fm' & S1' & S2' & Hob & HSb).
        pose proof (jinv_cross_choice N Ψ ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' i j oa ob b1 S0 x fm S1 S2 S0' x' fm' S1' S2'
          HJ Hcs' Hsa Hsb Haga Hagb Eob Hoa HSa Hob HSb Hst) as HJ'.
        pose proof HJ' as (Ψs1 & Hc1 & _ & _).
        pose proof (kc_cross_choice N ha hb ha' hb' Ψa Ψb Ψs0 Ψs1 qa qb q qa' qb' q' i j oa ob b1 _ _ Hc0 Hc1 Hsa Hsb Haga Hagb Hst Hk) as HK'.
        eexists W, Ψ, _, _, [ROff i (SSel oa b1) ∅ qa' _], [ROff j (SBra ob b1) ∅ qb' _], ∅, ∅, ∅.
        split_and!; [cs_tac|..].
        * by left.
        * cbn [schain srec_ok rq rΨ]. split_and!; try (intros ? ? ?; discriminate).
          -- apply soffer_x_of; [intros ? ? ?; discriminate|intros ? ? ?; discriminate|done|].
             by apply (ooffer_sel _ _ _ _ _ _ _ S0 x fm).
          -- by rewrite cfg_union_empty.
          -- done.
        * cbn [schain srec_ok rq rΨ]. split_and!; try (intros ? ? ?; discriminate).
          -- apply soffer_x_of; [intros ? ? ?; discriminate|intros ? ? ?; discriminate|done|].
             by apply (ooffer_bra _ _ _ _ _ _ _ S0' x' fm').
          -- by rewrite cfg_union_empty.
          -- done.
        * rewrite !cfg_union_empty. by split.
        * split_and!; [| |done|done|].
          -- apply csubj_cons; [|apply csubj_nil]. cbn [rev_ev ev_subj subjs smap].
             by rewrite set_map_singleton_L, <-(ech_gch _ _ Hha').
          -- apply csubj_cons; [|apply csubj_nil]. cbn [rev_ev ev_subj subjs smap].
             by rewrite set_map_singleton_L, <-(ech_gch _ _ Hhb'), Eob, ech_edual.
          -- left. split_and!; [repeat constructor; intros ? ? ?; discriminate|repeat constructor; intros ? ? ?; discriminate|intros ? ? ? ?; discriminate|intros ? ? ? ?; discriminate].
        * intros ? ? ? [=].
    - (* MLinkX *)
      subst ha' hb' qb' ev.
      assert (ev_tau (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2))) as Hτ by done.
      assert (∀ (h : cend → cend) y, ech (h y) ∉ ev_subj (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) →
        (csub o1 o2 ∘ h) y = h y) as Ecs.
      { intros h y Hy. simpl. apply csub_ne. intros E. apply Hy. simpl. rewrite E. apply elem_of_map_2. tss. }
      assert (cag ha (csub o1 o2 ∘ g) qa Ψa (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2))) as Hcga.
      { intros y Hy Hs. assert (g y = ha y) as Eg.
        { apply Hag. destruct Hy as [Hy|Hy]; [apply elem_of_union_r, chans_mproj, Hy|by apply elem_of_union_l]. }
        simpl. rewrite Eg. apply csub_ne. intros E. apply Hs. simpl. rewrite E. apply elem_of_map_2. tss. }
      assert (cag hb (csub o1 o2 ∘ hb) qb Ψb (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2))) as Hcgb.
      { intros y _ Hs. by apply Ecs. }
      assert (∀ r, set_map (gch g) (ev_subj (rev_ev r)) = (set_map ech ({[o2]} ∪ {[o1]} : gset cend) : gset chan) →
        csubj (csub o1 o2 ∘ g) [r] (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2))) as Hcsj.
      { intros r Er. apply csubj_cons; [|apply csubj_nil]. intros c (c0 & -> & Hcc)%elem_of_map.
        rewrite gch_csub_comp by done.
        assert (gch g c0 ∈ (set_map ech ({[o2]} ∪ {[o1]} : gset cend) : gset chan)) as Hin by (rewrite <-Er; by apply elem_of_map_2).
        simpl. case_decide; [apply elem_of_map_2; tss|]. revert Hin. rewrite !set_map_union_L, !set_map_singleton_L. tss. }
      destruct Hor as [Hpk|Hof].
      + destruct ea as [i' α k| |]; simpl in Hpk; try discriminate.
        assert (ev_tau (EvSolo i' α k)) as Hτa by done.
        assert (evnew (EvSolo i' α k) = ∅) as En.
        { injection Hpk as _ Eα _. destruct α; simpl in Eα; try discriminate. done. }
        assert (qa'.1 ## chans_of (mproj Ψa)) as Hfa.
        { pose proof (istep_C_sub _ _ _ Hsa) as Hs. rewrite En, union_empty_r_L in Hs.
          pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ Hc0 (jinv_csplit _ _ _ _ _ _ _ _ _ HJ)). tss. }
        destruct (Ota _ qa' Hsa Hτa Hfa) as (w & Ψa1 & Hct & Hw & HC).
        destruct (jinv_linkx_pick N Ψ ha hb g Ψa Ψa1 Ψb qa qb q qa' q' i o1 o2 _ HJ Hcs' Hg Hsa Hag Ho1a Hpk Hct Hst)
          as (Ψ' & Hct' & HJ').
        pose proof HJ' as (Ψs1 & Hc1 & _ & _).
        pose proof (kc_linkx_pick N ha hb g Ψa Ψa1 Ψb Ψs0 Ψs1 qa qb q qa' q' i o1 o2 _ Hc0 Hcs0 Hc1 Hg Hsa Hag Ho1a Ho1b Hpk Hct Hst Hk) as HK'.
        exists w, Ψ', Ψa1, Ψb, [RTau (EvSolo i' α k) qa' w Ψa1], [], ∅, ∅, ∅. split_and!; [pose proof Hpk as Hpk'; injection Hpk' as -> _ _; cs_tac|..].
        * by left.
        * cbn [schain srec_ok rq rΨ]. split_and!; try done. by rewrite cfg_union_empty.
        * cbn [schain srec_ok rq rΨ]. by rewrite cfg_union_empty.
        * rewrite !cfg_union_empty. by split.
        * split_and!; [|apply csubj_nil|done|done|].
          -- apply Hcsj. cbn [rev_ev]. rewrite <-(ev_subj_evmap g _ Hg). cbn [evmap]. rewrite Hpk. done.
          -- left. split_and!; [constructor; [exact Hτa|constructor]|constructor|intros ? ? ? ?; discriminate|intros ? ? ? ?; discriminate].
        * intros ? ? ? [=].
      + destruct (evmap_offer_inv _ _ _ _ Hof) as (σa & -> & Eσ).
        pose proof (Hagl ltac:(intros ? ? ? ? [=])) as Hag'. clear Hag. rename Hag' into Hag.
        destruct σa as [| | | | |os]; simpl in Eσ; try discriminate. injection Eσ as Eos.
        destruct (pm_link_shape κ N W Ψa Ta qa i os qa' HPa Hsa)
          as (a1 & a2 & S1 & S2 & x & fm1 & fm2 & -> & Hne & H1 & H2 & Hlok & Hpl).
        assert (g a1 ≠ g a2) as Hgne.
        { assert (∀ a, a ∈ dom Ψa → g a = ha a) as Hga.
          { intros a Ha. apply Hag. apply elem_of_union_r, chans_mproj, Ha. }
          rewrite !Hga by (by eapply elem_of_dom_2).
          destruct Hc0 as [Hka _ _ _ _ _ _ _ _].
          apply (kinj_ne ha Ψa); [done|by eapply elem_of_dom_2|by eapply elem_of_dom_2|done]. }
        assert (set_map (gch g) (ev_subj (EvOffer i (SLink ({[a1]} ∪ {[a2]})))) = (set_map ech ({[o2]} ∪ {[o1]} : gset cend) : gset chan)) as Esj.
        { rewrite <-(ev_subj_evmap g _ Hg). cbn [evmap smap subjs ev_subj]. rewrite <-Eos. by rewrite (union_comm_L {[o2]}). }
        destruct (link_pair g a1 a2 o1 o2 Hgne (eq_sym Eos)) as [[E1 E2]|[E1 E2]].
        * destruct (jinv_linkx_offer κ N Ψ W ha hb g Ψa Ψb qa qb q qa' q' i o1 o2 a1 a2 S1 S2 x fm1 fm2
            HJ Hcs' Hg Hsa Hag E1 E2 Hne H1 H2 Hlok Hpl Hst) as (Hoa & Ψ' & Hct' & HJ').
          pose proof HJ' as (Ψs1 & Hc1 & _ & _).
          pose proof (kc_linkx_offer N ha hb g Ψa Ψb Ψs0 Ψs1 qa qb q qa' q' i o1 o2 a1 a2 Hc0 Hcs0 Hc1 Hg Hsa ltac:(intros o Ho'; apply Hag; apply elem_of_union in Ho' as [Ho'|Ho']; [apply elem_of_union_l, live_l, Ho'|by apply elem_of_union_r]) E1 E2 ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2) Ho1a Ho1b Hst Hk) as HK'.
          exists W, Ψ', (delete a1 (delete a2 Ψa)), Ψb, [ROff i (SLink ({[a1]} ∪ {[a2]})) ∅ qa' (delete a1 (delete a2 Ψa))],
            [], ∅, ∅, ∅.
          split_and!; [cs_tac|..].
          -- left. split_and!; [done|done|apply wext_refl].
          -- cbn [schain srec_ok rq rΨ]. split_and!; try (intros ? ? ?; discriminate).
             ++ apply soffer_x_of; [intros ? ? ?; discriminate|intros ? ? ?; discriminate|done|done].
             ++ by rewrite cfg_union_empty.
             ++ done.
          -- cbn [schain srec_ok rq rΨ]. by rewrite cfg_union_empty.
          -- rewrite !cfg_union_empty. by split.
          -- split_and!; [by apply Hcsj|apply csubj_nil|done|done|].
             left. split_and!; [repeat constructor; intros ? ? ?; discriminate|repeat constructor; intros ? ? ?; discriminate|intros ? ? ? ?; discriminate|intros ? ? ? ?; discriminate].
          -- intros ? ? ? [=].
        * assert (({[a1]} ∪ {[a2]} : gset cend) = {[a2]} ∪ {[a1]}) as Ec by apply union_comm_L.
          rewrite Ec in Hsa, Hlok, Hpl, Esj.
          assert (Ψa !! a1 = Some ((S1, pt_dual (pt_dual x)), fm1)) as H1' by (by rewrite pt_dual_dual).
          destruct (jinv_linkx_offer κ N Ψ W ha hb g Ψa Ψb qa qb q qa' q' i o1 o2 a2 a1 S2 S1 (pt_dual x) fm2 fm1
            HJ Hcs' Hg Hsa Hag E2 E1 (not_eq_sym Hne) H2 H1' Hlok Hpl Hst) as (Hoa & Ψ' & Hct' & HJ').
          pose proof HJ' as (Ψs1 & Hc1 & _ & _).
          pose proof (kc_linkx_offer N ha hb g Ψa Ψb Ψs0 Ψs1 qa qb q qa' q' i o1 o2 a2 a1 Hc0 Hcs0 Hc1 Hg Hsa ltac:(intros o Ho'; apply Hag; apply elem_of_union in Ho' as [Ho'|Ho']; [apply elem_of_union_l, live_l, Ho'|by apply elem_of_union_r]) E2 E1 ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2) Ho1a Ho1b Hst Hk) as HK'.
          exists W, Ψ', (delete a2 (delete a1 Ψa)), Ψb, [ROff i (SLink ({[a2]} ∪ {[a1]})) ∅ qa' (delete a2 (delete a1 Ψa))],
            [], ∅, ∅, ∅.
          split_and!; [cs_tac|..].
          -- left. split_and!; [done|done|apply wext_refl].
          -- cbn [schain srec_ok rq rΨ]. split_and!; try (intros ? ? ?; discriminate).
             ++ apply soffer_x_of; [intros ? ? ?; discriminate|intros ? ? ?; discriminate|done|done].
             ++ by rewrite cfg_union_empty.
             ++ done.
          -- cbn [schain srec_ok rq rΨ]. by rewrite cfg_union_empty.
          -- rewrite !cfg_union_empty. by split.
          -- split_and!; [by apply Hcsj|apply csubj_nil|done|done|].
             left. split_and!; [repeat constructor; intros ? ? ?; discriminate|repeat constructor; intros ? ? ?; discriminate|intros ? ? ? ?; discriminate|intros ? ? ? ?; discriminate].
          -- intros ? ? ? [=].
  Qed.
End comp.


(** The composite's position, either side acting. *)
Theorem comp κ N Ta Tb Cta Ctb Csa Csb W Ψ ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' ev :
  jinvk N Ψ ha hb Ψa Ψb qa qb q →
  (∀ n, Pm κ (Some N) n W Ψa Ta (erase qa)) → (∀ n, Pm κ (Some N) n W Ψb Tb (erase qb)) →
  csplit ha' hb' qa' qb' q' → istep q ev q' →
  otau N Cta W Ψa qa → osend κ N Ta Csa W Ψa qa →
  otau N Ctb W Ψb qb → osend κ N Tb Csb W Ψb qb →
  cmove (chans_of (mproj Ψa)) (chans_of (mproj Ψb)) ha hb ha' hb' qa qb qa' qb' ev ∨
  cmove (chans_of (mproj Ψb)) (chans_of (mproj Ψa)) hb ha hb' ha' qb qa qb' qa' ev →
  (ev_tau ev ∧ q'.1 ## chans_of (mproj Ψ)) ∨ (∃ i o v, ev = EvOffer i (SSend o v)) →
  comp_concl κ N Cta Ctb Csa Csb W Ψ ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' ev.
Proof.
  intros HJ HPa HPb Hcs' Hst Ota Osa Otb Osb [Hm|Hm] Hk.
  - by apply (comp_a κ N Ta Tb Cta Ctb Csa Csb W Ψ ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' ev).
  - destruct (comp_a κ N Tb Ta Ctb Cta Csb Csa W Ψ hb ha hb' ha' Ψb Ψa qb qa q qb' qa' q' ev
      (jinvk_sym _ _ _ _ _ _ _ _ _ HJ) HPb HPa (csplit_sym _ _ _ _ _ Hcs') Hst Otb Osb Hm Hk)
      as (w & Ψ' & Ψb' & Ψa' & rb & ra & Zb & Za & X' & Hcs2 & Hc & Hb & Ha & HJ' & Hfl & Hsx).
    exists w, Ψ', Ψa', Ψb', ra, rb, Za, Zb, X'. split_and!; [by apply cshape2_sym|done|done|done|by apply jinvk_sym|by apply cflow_sym|].
    intros i o v E. destruct (Hsx i o v E) as [H1 H2]. split; [done|]. intros e en He Hl.
    pose proof HJ' as [(Ψs1 & Hc1 & _ & _) _]. destruct Hc1 as [_ _ Hd _ _ _ _ _ _].
    rewrite <-(cU_sym _ _ _ _ Hd). by apply H2.
Qed.
