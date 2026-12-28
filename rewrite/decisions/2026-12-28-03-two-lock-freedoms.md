# Two definitions of lock freedom

Decided 2026-12-28. We state both, because the fair-run one is what adequacy proves and the reachability one is the standard in the session-type literature.

Example. A pending thread must take part in every maximal weakly fair run (`lock_free`), or be able to take part from every reachable process (`lock_free_reachable`, Padovani 2014, Definition II.1).
