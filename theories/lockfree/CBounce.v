(** * The counter conditions of P allow a bounce with no descent (P_LF v2, stage 3, item 5)

    The per-move counter conditions of P at mode [Some N] for one round
    of the bounce in the counterexample to (M1) (RC/STATE.md, run 8):
    side b hands the end ō to side a at one unit below its view ([mhop]),
    side a receives it while it holds o (the channel becomes restricted
    in a) and later extrudes ō again, where Q-Send asks only [mext] and
    [mwf] of a restricted end that leaves. The view of ō goes 2, 1, 2, ...
    and the conditions of both moves hold at every round. F2 excludes
    it ([bounce_f2]). *)

From GV Require Import lockfree.OpenRun.

Section bounce.
  Context (S : sty) (y : point) (c : chan).

  Definition ob : cend := ENeg c.
  Definition oa : cend := EPos c.

  (** b's hop: the moved interface end ō from view (2, 2) to (1, 2). *)
  Lemma bounce_hop_b : ¬ idle S →
    mhop {[ob := ((S, y), (Some 2, Some 2))]} {[ob := ((S, y), (Some 1, Some 2))]}.
  Proof.
    intros _. split.
    - intros o f Ho Hf _. unfold mctr in Hf. rewrite lookup_fmap in Hf.
      apply elem_of_dom in Ho as [en Hen]. rewrite Hen in Hf. simpl in Hf.
      apply lookup_singleton_Some in Hen as [<- <-]. injection Hf as <-. simpl. lia.
    - intros o en en' H1 H2. apply lookup_singleton_Some in H1 as [<- <-].
      apply lookup_singleton_Some in H2 as [_ <-]. simpl. split; lia.
  Qed.

  (** a's extrusion: the restricted end ō leaves at view (2, 2), its dual o
      joins a's interface at (1, 1); N = 3. *)
  Lemma bounce_ext_a :
    mext (Some 3) {[ob := (S, y)]} {[ob := ((S, y), (Some 2, Some 2))]} {[oa := ((dual S, pt_dual y), (Some 1, Some 1))]} ∧
    mwf {[ob := ((S, y), (Some 2, Some 2))]} ∧ mwf {[oa := ((dual S, pt_dual y), (Some 1, Some 1))]}.
  Proof.
    split_and!.
    - intros o en en' Ho H1 H2. apply lookup_singleton_Some in H1 as [<- <-].
      assert (edual ob = oa) as E by done. rewrite E in H2.
      rewrite lookup_union_Some_raw, !lookup_singleton_eq in H2.
      destruct H2 as [H2|[H2 _]]; [|done]. injection H2 as <-. split.
      + unfold tsum_ok. simpl. lia.
      + apply ssub_refl.
    - intros o en H. apply lookup_singleton_Some in H as [_ <-]. simpl. lia.
    - intros o en H. apply lookup_singleton_Some in H as [_ <-]. simpl. lia.
  Qed.
  (** F2 (lockfree/OpenRun.v, [pf2]) excludes the bounce: side a received
      ō at counter 1 and its channel stayed restricted with no event on it,
      so F2 bounds the counter of ō in a's payload environment by
      [ftick (Some 1)] = 0, while V at the payload type S^{2,2} of c' asks
      a counter of at least 2 ([Vm_sess_iff]). No choice of a's policy at
      the extrusion meets both, so side a has no policy with [ptotal] and
      [pf2] and is not in P_LF. *)
  Lemma bounce_f2 f : fle (Some 2) f → fle f (ftick (Some 1)) → False.
  Proof. destruct f as [n|]; simpl; lia. Qed.
End bounce.
