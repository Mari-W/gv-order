# Select and branch stay primitive

Decided 2026-12-28. Encoding `select_l c` as sending `inj_l d̄` for a fresh channel `d` breaks under the equivalence `⊕{l: S_l}; T ≡ ⊕{l: S_l; T}`, because the two sides encode to different payloads.

Counterexample. `⊕{l: Skip, r: Skip}; End ≡ ⊕{l: End, r: End}`, but the first encodes to `!(Skip ⊕ Skip); End` and the second to `!(End ⊕ End)`, which are not equivalent.
