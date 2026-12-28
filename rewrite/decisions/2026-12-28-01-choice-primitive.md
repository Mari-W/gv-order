# Select and branch stay primitive

Decided 2026-12-28. Encoding `select_l c` as sending `inj_l d̄` for a fresh channel `d` breaks under the equivalence `⊕{l: S_l}; T ≡ ⊕{l: S_l; T}`, because the two sides encode to different payloads.

Counterexample. `⊕{l: Skip, r: Skip}; !1 ≡ ⊕{l: !1, r: !1}`, but the first encodes to `!(Skip ⊕ Skip); !1`, which sends the unit on the old channel, and the second to `!(?1 ⊕ ?1)`, which sends it on the new one.
