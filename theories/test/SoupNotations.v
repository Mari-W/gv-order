(** * The notations of stages S8 and S9 parse and print as written *)

From GV Require Import soup.LFAdequacy soup.LFTyped.

Check (λ W n Σ T a, a ∈ S^{W} _ n⟦Σ ⊢ T⟧).
Check (λ W Σ p T, Σ ⊪_W p : T).
Check idle_dual.
Check lfsoup_step.
Check soup_no_free_divergence.
Check lf_adequacy.
Check lf_thread_progress.
Check (λ η W Σ p T, Σ ⊩^η _ W p : T).
Check lf_fundamental.
Check lf_soundness.
