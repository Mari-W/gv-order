# Select and branch stay primitive

Decided 2026-12-28. Choice cannot be encoded by sending a fresh channel inside an injection, because the encoding does not respect type equivalence, and type equivalence is the full equivalence of context-free session types.

That equivalence lets choice distribute over sequencing:

    ⊕{l: S_l}; T  ≡  ⊕{l: S_l; T}

The encoding of `select_l c` sends `inj_l d̄` on `c` for a fresh channel `d`. It reads the protocol of `c` at its head choice, and the two sides of the law have different heads:

- read as `⊕{l: S_l}; T`, the arm `S_l` runs on `d` and `c` continues with `T`, so `c : !(S̄_1 ⊕ S̄_2); T`;
- read as `⊕{l: S_l; T}`, the arm `S_l; T` runs on `d` and `c` ends, so `c : !((S_1; T)‾ ⊕ (S_2; T)‾). End`.

These two payload types are not equivalent.

## The example

Take `S_1 = S_2 = Skip` and `T = !1. End`, so that

    ⊕{l: Skip, r: Skip}; !1. End  ≡  ⊕{l: !1. End, r: !1. End}.

The client is typed at the left form and the server at the dual of the right form. Since the types are equivalent, the two connect, and the source program runs to completion.

    client c  =  let c = select_l c in let c = send ⟨(), c⟩ in close c
    server c' =  case branch c' { inj_l y ↦ let ⟨u, y⟩ = recv y in close y ;
                                   inj_r y ↦ … }

Each component is translated at its own type:

    client c  =  let ⟨d, d̄⟩ = new in let c = send ⟨inj_l d̄, c⟩ in
                 discard d; let c = send ⟨(), c⟩ in close c
    server c' =  let ⟨x, c'⟩ = recv c' in close c';
                 case x { inj_l y ↦ let ⟨u, y⟩ = recv y in close y ; … }

The translated client sends `()` on `c`, while the translated server waits for it on `y`, the dual of `d`, which the client has already discarded. Neither can move, so the translation of a deadlock-free program deadlocks.

An encoding only works with a weaker equivalence that drops distributivity. The tree examples need distributivity, because a selection on `TreeChannel; α` reads the head `⊕{Leaf: Skip; α, Node: …; α}`.
