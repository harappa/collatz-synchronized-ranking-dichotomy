import CollatzProof.Buchi.R3.H4.Defs
import CollatzProof.Buchi.R3.H4.U_U15b

/-!
# Implementation `U_U9` of `R3/H4`: `H4.densSUp` ($K = 1$) from the version with waiting

Upstream: `U_U15b` (`densSUp_wait`).
Build `DescWaitOff R 1 E` from `DescOff R E`, and apply `densSUp_wait` with `K = 1`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

/-- Main theorem (`H4.densSUp`). -/
theorem densSUp : densSUp_stmt.{u} := by
  intro σ _ k hk R A hA htrans hwf E hE hD
  refine densSUp_wait hk 1 le_rfl hA htrans hwf E hE ?_
  intro n hn hnE
  exact ⟨1, le_rfl, le_rfl, by simpa using hD n hn hnE⟩

/-- Main theorem. -/
theorem densSUp_pos : densSUp_pos_stmt.{u} := densSUp_pos_of_densSUp densSUp

end Collatz.Buchi.R3.H4
