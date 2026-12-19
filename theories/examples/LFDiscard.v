(** * Discard beside a loop, lock free

      thr  = λu. let ∗ = u in
             let ⟨c, c′⟩ = new in                            c : Skip, c′ : Skip
             let ∗ = spawn (λv. let ∗ = v in discard c′) in
             discard c
      main = let ∗ = spawn thr in cs_main

    cs_main is the client and server cycle of examples/ClientServer.v,
    two threads that loop forever. The thread thr creates a channel at
    Skip, hands one end to a child, and both discard their ends
    ([e_discard], static/Typing.v). The first discard releases the
    channel, the second drops the free end it leaves behind, and neither
    waits for the other. The program types under ⊩ at N = 6 in the world
    of the client and server ([dis_typedN]) and is lock free
    ([dis_lock_free]). *)

From GV Require Export examples.LFTools examples.LFClientServer.

Definition dis_thr : expr :=
  Lam (LetU (Var 0) (let_new
    (LetU (ESpawn (Lam (LetU (Var 0) (EDiscard (Var 1))))) (EDiscard (Var 1))))).

Definition dis_main : expr := LetU (ESpawn dis_thr) cs_main.

Lemma dis_typedN : ∃ c, typed W_cs (Some tt) ∅ hc_empty [] (∅, None) dis_main TUnit c.
Proof.
  destruct csl_typedN as [c2 H2]. eexists _.
  { unfold dis_main, dis_thr.
  eapply e_letu_; [apply lsplit_nil| |apply lage_nil|exact H2].
  eapply e_spawn_lam; [apply thage_empty|lage_tac|].
  eapply e_letu_; [lsplit_tac (Var 0) EUnit| | | ].
  { eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  unfold let_new.
  eapply e_let_; [lsplit_tac ENew EUnit| | | ].
  { eapply (e_new' _ (Some 6) _ _ _ _ SSkip); [spare_tac|apply cs_wf_new|contr_tac]. }
  lage_tac.
  eapply e_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap option_fmap option_map insert list_insert].
  eapply e_letp_; [lsplit_tac (Var 0) EUnit| | | ].
  { eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  eapply e_letu_; [lsplit_tac (ESpawn (Lam (LetU (Var 0) (EDiscard (Var 1))))) (EDiscard (Var 1))| | | ].
  { eapply e_spawn_lam; [apply thage_empty|lage_tac|].
    eapply e_letu_; [lsplit_tac (Var 0) (EDiscard (Var 1))| | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    eapply e_discard; [|eapply e_var'; [reflexivity|]; spare_tac]. vm_compute. reflexivity. }
  lage_tac.
  eapply e_discard; [|eapply e_var'; [reflexivity|]; spare_tac]. vm_compute. reflexivity. }
  Unshelve. all: first [exact None | simpl; lia | simpl; done].
Qed.

Theorem dis_lftyped : ∃ N, ∅ ⊩^(khalf (Some N)) _ W_cs (∅, {[+ dis_main +]}) : TUnit.
Proof.
  destruct dis_typedN as (c & Ht). exists 6.
  eapply lf_main_typed; [apply W_cs_wf|constructor|exact Ht].
Qed.

Theorem dis_lock_free : excluded_middle → functional_choice → lock_free (∅, {[+ dis_main +]}).
Proof.
  intros EM FC. destruct dis_typedN as (c & Ht).
  eapply (lf_main EM FC); [apply W_cs_wf|constructor|exact Ht].
Qed.
