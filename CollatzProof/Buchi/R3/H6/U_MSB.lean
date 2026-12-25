import CollatzProof.Buchi.R3.H6.Defs
import CollatzProof.Buchi.R3.H6.U_MAIN
import Mathlib.Computability.NFA

/-!
# `R3/H6`, implementation `U_MSB`: the corollary `za_msb_stmt`

Upstream: `za` of `U_MAIN.lean`.
The language of a DFA reading from the most significant digit, reversed, is regular (`Language.IsRegular.reverse`; the universe of the
state type is brought back to `Type u` by `Language.isRegular_iff`); with the resulting DFA, prove `RelRecognizedByZ` and apply `za`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H6

open Collatz.Buchi

universe u

/-- **The corollary `za_msb_stmt`** (a DFA reading from the most significant digit). -/
theorem za_msb : za_msb_stmt.{u} := by
  intro τ _ R N hN htrans hwf
  have hreg : N.accepts.IsRegular := Language.isRegular_iff.mpr ⟨τ, inferInstance, N, rfl⟩
  obtain ⟨σ, hσ, M, hM⟩ := Language.isRegular_iff.{_, u}.mp hreg.reverse
  have hMZ : RelRecognizedByZ R M := by
    intro y x
    rw [hM, Language.mem_reverse]
    exact hN y x
  exact za hMZ htrans hwf

end Collatz.Buchi.R3.H6
