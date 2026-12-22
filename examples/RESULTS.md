# CHC encodings of the examples of weidner2026semantic

Z3 4.13.3, `timeout 120 z3 <file>`. For cycle files sat means acyclic and unsat means a cycle. Four files (B.10a, B.11a, B.11b and nothing else) ask derivability of one fact instead. There sat means the fact is not derivable. Brute force is `/tmp/claude-1000/s/672033100087/scratchpad/bf.py`, typed separately from the generator. Its window is offsets 0..12, depth or round 0..12, and walks of length at most 7.

| Example | File | PDF page | Expected | Z3 | Time | Brute force | Notes |
|---|---|---|---|---|---|---|---|
| 2.10 Delegation | ex2_10_deleg | 8 (C_d), 9 | sat | sat | 0.05 s | agrees (no cycle) | Five ground facts plus program order at every offset |
| 2.11 Bit, left branch | ex2_11_bit_left | 9-10 | sat | sat | 0.03 s | agrees | Facts from the "owes" column of the p.10 table |
| 2.11 Bit, right branch | ex2_11_bit_right | 9-10 | sat | sat | 0.03 s | agrees | |
| 2.11 Bit, both branches in one Γ | ex2_11_bit_union | 9-10 | sat | sat | 0.03 s | agrees | p.10 says one constraint states the facts of both branches |
| 2.11 Bit, PGV reading | ex2_11_bit_pgv | 10, 20, 33 | unsat | unsat | 0.03 s | agrees (cycle) | Facts derived by me. I collapse x and dual(x) to one point (the hatted reading of Sec. 6) and apply it to the union |
| 3.6 Ready and blocked threads | ex3_6_world | 11 | sat | sat | 0.02 s | agrees | One-fact world a ≺ dual(b). The readiness claim itself is not checked |
| 4.1 Received chain | ex4_1_chain | 17, 18 | sat | sat | 0.09 s | agrees | Second index b = depth n. The model is lexicographic (depth, offset) |
| 5.2 Context-free walks | sec5_2_walks | 19 | sat | timeout | 120 s (twice) | agrees | Exact word encoding (w, p) in base 4. See below |
| B.2 Cyclic topology | exB2_cycle | 29, 33 | sat | sat | 0.03 s | agrees | Main-thread fact ι1 ≺ dual(ι2) is printed for B.3 and carried over by me |
| B.3 Deadlocked process | exB3_blocked | 30, 33 | unsat | unsat | 0.02 s | agrees (cycle) | Facts from Section C |
| B.4 Channel or nothing | exB4_some_none | 30 (uses C_d of p.8) | sat | sat | 0.04 s | agrees | Same constraint as 2.10 |
| B.5 Request and reply | exB5_reqrep | 30 | sat | sat | 0.02 s | agrees | Round k is the offset |
| B.6 Forwarder | exB6_fwd | 31 | sat | sat | 0.10 s | agrees | Second index b = k for field names y_k, z_k |
| B.7 Kobayashi forwarder server | exB7_fwsrv | 31 | sat | sat | 0.03 s | agrees | Descending in depth, hatted facts. The model is lexicographic (reversed depth, offset), as the paper says |
| B.8 Factorial server | exB8_factorial | 32 (constraint of B.7) | sat | sat | 0.03 s | agrees | Same constraint as B.7 |
| Thm B.10, derivability | exB10a_one_round_derive | 32 | sat (not derivable) | sat | 0.02 s | agrees (not reachable) | Query ι+ ≺ dual(ι')+ from C1 and program order |
| Thm B.10, rank witness | exB10b_rank_world | 32 | sat | sat | 0.06 s | agrees | C1 plus the reversed fact dual(ι')+ ≺ ι+ that the paper's rank puts in place |
| Thm B.11, C = ∅ | exB11a_no_constraint | 32 | sat (not derivable) | sat | 0.02 s | agrees | Query ι ≺ dual(ι') |
| Thm B.11, C = {ι ≺ dual(ι')} | exB11b_with_constraint | 32 | unsat (derivable) | unsat | 0.02 s | agrees (reachable) | |
| Thm B.12, reduced scheduler | exB12a_reversed_agent | 33 | unsat | unsat | 0.02 s | agrees (cycle) | Opaque points x, y |
| Thm B.12, Milner's scheduler | exB12b_milner_reversed | 33 | unsat | unsat | 0.04 s | agrees (cycle) | Opaque points r0, r1, r2 |
| Thm B.13 Cyclic forwarding | exB13_badlink | 33 | unsat | unsat | 0.02 s | agrees (cycle) | |
| Sec. C "What stays out" | secC_stays_out | 33 | unsat | unsat | 0.02 s | agrees (cycle) | Deadlock-free program the system rejects |

## Section 5.2

Z3 timed out on `sec5_2_walks.smt2` in both versions. The first version put W(w,p) into the step clauses as well. That gave two predicate atoms per body and broke the linear convention of `chain.smt2`. I changed the step guards to w ≥ 0, which is exact because every path ends at a walk point or at ζ. The file header records the change. The second version also timed out at 120 s. A few Spacer options timed out at 20 s too, and `fp.spacer.global=true` answered unknown.

I checked a hand-written interpretation in `/tmp/claude-1000/s/672033100087/scratchpad/walks_cert.smt2`. It uses W(w,p) := w ≥ 0 ∧ p ∈ {0,1} and R(xw,xp,w,p) := xw ≥ 0 ∧ (w = −1 ∨ w > xw). Z3 shows every one of the 13 clauses valid under it, with each negation unsat. The clause system is therefore satisfiable and the facts are acyclic. Z3's Horn engine did not find this itself.

## Skipped

- B.1 (exchange): no fact or order is printed. One channel is used with no other end held.
- B.9 (Milner's cyclic scheduler): only the placement of the points (ι^{+2k}, dual(ι)^{+2k}, empty creation constraint) is printed, not the facts the derivation owes. Its rejection variant is encoded as B.12b.
- 3.7: the same world as 3.6 with a future. The claim is about readiness and adds no fact.
- Table 4 (Appendix D): lists the premises of 2.10. Each one is discharged by C_d, program order or the hypothesis dual(ι)+ ≺ φ, and adds no fact to C_d.
- Section 5.1 select/branch schemes: these are constant schemes, not examples.
- The Section 5.2 programs (sendTree, treeSum, the classic deadlock): no facts are printed.
