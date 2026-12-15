(** * Soundness of the algorithmic judgment

    [algo_sound]: an algorithmic derivation of an annotated term gives a
    declarative derivation of its erasure, at the same contexts, type
    and cost, in both modes. *)

From GV Require Export algorithmic.Algo.

Lemma lenv_sinst_ids Δ : lenv_sinst SVar Δ = Δ.
Proof.
  induction Δ as [|[T|] Δ IH]; simpl; [done| |by rewrite IH].
  rewrite IH. f_equal. f_equal. by apply sinst_id_mut.
Qed.

Lemma tenv_sinst_ids Θ : tenv_sinst SVar Θ = Θ.
Proof.
  apply map_eq. intros o. unfold tenv_sinst. rewrite lookup_fmap.
  destruct (Θ !! o) as [[S x a mt]|]; [|done]. simpl. unfold tentry_sinst. simpl.
  by rewrite sinst_ids.
Qed.

(** ** One instance of a generalized abstraction types it at all instances *)

Lemma gen_body_all W N Θ Γ Δ F e k T c' M :
  tenv_contr Θ → lenv_contr Δ → tefv Θ ≤ M → lfv Δ ≤ M → tfv T - k ≤ M →
  typed W N Θ Γ Δ F e (sinst_ty (slist (box_inst M k)) T) c' →
  ∀ ss, length ss = k → sinsts N ss →
  typed W N Θ Γ Δ F e (sinst_ty (slist ss) T) c'.
Proof.
  intros HΘ HΔ HM1 HM2 HM3 H ss Hk Hss.
  set (φ := λ b, if decide (b < M) then SVar b else slist ss (b - M)).
  destruct (sinst_ok_slist N ss Hss) as (Hc & Hs & Hd).
  assert (sinst_ok N φ) as Hok.
  { unfold φ. split_and!.
    - intros a. case_decide; [done|apply Hc].
    - intros a. case_decide; [done|apply Hs].
    - intros HN a. case_decide; [done|by apply Hd]. }
  pose proof (typed_sinst _ _ _ _ _ _ _ _ _ H φ Hok HΘ HΔ) as H'.
  assert (tenv_sinst φ Θ = Θ) as E0.
  { rewrite <-(tenv_sinst_ids Θ) at 2. apply tenv_sinst_fv.
    intros a Ha. unfold φ. case_decide as Ha'; [done|].
    exfalso. apply Ha'. lia. }
  assert (lenv_sinst φ Δ = Δ) as E1.
  { rewrite <-(lenv_sinst_ids Δ) at 2. apply lenv_sinst_fv.
    intros a Ha. unfold φ. case_decide as Ha'; [done|].
    exfalso. apply Ha'. lia. }
  assert (sinst_ty φ (sinst_ty (slist (box_inst M k)) T) = sinst_ty (slist ss) T) as E2.
  { rewrite sinst_ty_sinst. apply sinst_fv_mut. intros a Ha. unfold compose.
    destruct (decide (a < k)) as [Hak|Hak].
    - unfold slist at 1. rewrite box_inst_lookup by done. cbn [sinst]. unfold φ.
      case_decide; [lia|]. f_equal. lia.
    - assert (slist (box_inst M k) a = SVar (a - k)) as ->.
      { unfold slist. rewrite lookup_ge_None_2 by (rewrite box_inst_length; lia).
        rewrite box_inst_length. done. }
      cbn [sinst]. unfold φ. case_decide; [|lia].
      unfold slist. rewrite lookup_ge_None_2 by lia. f_equal. lia. }
  rewrite E0, E1, E2 in H'. exact H'.
Qed.

(** ** Soundness *)

Section sound.
  Context (W : sworld) (N : mode).

  Theorem algo_sound :
    (∀ Θ Γ Δ F t T c, syn W N Θ Γ Δ F t T c → typed W N Θ Γ Δ F (erase t) T c) ∧
    (∀ Θ Γ Δ F t T c, chk W N Θ Γ Δ F t T c → typed W N Θ Γ Δ F (erase t) T c).
  Proof.
    apply syn_chk_mut; intros; simpl.
    - by apply e_unit.
    - by apply e_var.
    - by apply e_chan.
    - (* App *)
      eapply e_app; [by eapply tpart_tsplit|by eapply lpart_lsplit|done| |exact H|done|done|exact H0|done]; done.
    - (* Pair *)
      eapply e_pair; [by eapply tpart_tsplit|by eapply lpart_lsplit| | |exact H|done|done|exact H0|done]; done.
    - (* LetU *)
      eapply e_letu; [by eapply tpart_tsplit|by eapply lpart_lsplit|exact H|done|done|exact H0].
    - (* LetP *)
      eapply e_letp; [by eapply tpart_tsplit|by eapply lpart_lsplit|exact H|done|done|exact H0].
    - by eapply e_force.
    - by eapply e_instp.
    - by eapply e_insts.
    - by eapply e_instc.
    - by eapply e_send.
    - by eapply e_recv.
    - by eapply e_close.
    - by eapply e_select.
    - by eapply e_branch.
    - by eapply e_link.
    - by eapply e_spawn.
    - by apply e_new.
    - by apply e_at.
    - by apply e_fresh.
    - (* Asc *)
      eapply e_sub; [exact H|apply tsub_refl|done|done].
    - eapply e_open; [eassumption|by eapply aopen_ex_open|done|done|done].
    - (* Rec *)
      match goal with Hr : recable _ |- _ => destruct Hr as [b Eb] end.
      rewrite Eb in *. rewrite derec_rename. by apply e_rec.
    - (* Lam *)
      eapply e_abs; [done|done|done|done|done|].
      eapply e_sub; [exact H|apply tsub_refl|done|done].
    - by apply e_inj.
    - (* Case *)
      eapply e_case; [by eapply tpart_tsplit|by eapply lpart_lsplit|exact H|done|done|exact H0|exact H1].
    - (* Box *)
      apply e_box; [done|done|].
      eapply e_sub; [exact H|apply tsub_refl|done|done].
    - (* Gen-Pt *)
      by apply e_genp.
    - (* Gen-Sess *)
      apply e_gens; [done|done|].
      eapply gen_body_all; [done|done| | | |done]; unfold gen_base; lia.
    - (* Gen-Imp *)
      by eapply e_genc.
    - (* Gen-Pt on a λ *)
      by apply e_genp.
    - (* Gen-Sess on a λ *)
      apply e_gens; [done|done|].
      eapply gen_body_all; [done|done| | | |done]; unfold gen_base; lia.
    - (* Gen-Imp on a λ *)
      by eapply e_genc.
    - (* Gen-Pt on a box *)
      by apply e_genp.
    - (* Gen-Sess on a box *)
      apply e_gens; [done|done|].
      eapply gen_body_all; [done|done| | | |done]; unfold gen_base; lia.
    - (* Gen-Imp on a box *)
      by eapply e_genc.
    - by eapply e_pack.
    - by eapply e_conj.
    - (* LetU, checked *)
      eapply e_letu; [by eapply tpart_tsplit|by eapply lpart_lsplit|exact H|done|done|exact H0].
    - (* LetP, checked *)
      eapply e_letp; [by eapply tpart_tsplit|by eapply lpart_lsplit|exact H|done|done|exact H0].
    - (* Pair, checked *)
      eapply e_pair; [by eapply tpart_tsplit|by eapply lpart_lsplit| | |exact H|done|done|exact H0|done]; done.
    - (* Open, checked *)
      eapply e_open; [eassumption|by eapply aopen_ex_open|done|done|done].
    - eapply e_sub; [exact H|done|apply fle_refl|done].
  Qed.

  (** An ascription node types its erasure as the ascription (e : T)
      at T, through E-Asc with ≈ at T itself. *)
  Corollary algo_sound_asc Θ Γ Δ F t T c :
    syn W N Θ Γ Δ F (AAsc T c t) T c → typed W N Θ Γ Δ F (EAsc (erase t) T) T c.
  Proof.
    intros H. inversion H; subst.
    eapply e_asc; [|apply teq_refl|done].
    eapply e_sub; [by apply (proj2 algo_sound)|apply tsub_refl|done|done].
  Qed.
End sound.
