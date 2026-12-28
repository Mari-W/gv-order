# Select and branch stay primitive

Decided 2026-12-28. Encoding `select_l c` as sending `inj_l d̄` for a fresh channel `d` breaks under the equivalence `⊕{l: S_l}; T ≡ ⊕{l: S_l; T}`, because the two sides encode to different payloads.

Counterexample. The client is typed at `⊕{l: Skip, r: Skip}; !1. End`, the server at the dual of the equivalent `⊕{l: !1. End, r: !1. End}`:

    client c  =  let ⟨d, d̄⟩ = new in let c = send ⟨inj_l d̄, c⟩ in
                 discard d; let c = send ⟨(), c⟩ in close c
    server c' =  let ⟨x, c'⟩ = recv c' in close c';
                 case x { inj_l y ↦ let ⟨u, y⟩ = recv y in close y ; … }

The client sends `()` on `c`, and the server waits for it on `y`, whose dual the client has discarded. The encoded programs deadlock.
