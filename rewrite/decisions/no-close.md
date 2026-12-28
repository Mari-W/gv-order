# No close, no End

Decided 2026-12-28. A channel ends at Skip and each side discards it, because a synchronising close is a unit message followed by discard.

Example. `close c ≜ discard (send ⟨(), c⟩)` and `wait c ≜ let ⟨(), c⟩ = recv c in discard c`, so End becomes `!1` on one side and `?1` on the other.
