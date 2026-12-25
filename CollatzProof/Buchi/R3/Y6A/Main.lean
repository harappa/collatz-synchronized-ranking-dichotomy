/-
Bundling of Theorem `Y6A.y6a`. The implementation is `U_U1`, `U_U2`, `U_U3`. The statements are in `Statements.lean`.
-/
import CollatzProof.Buchi.R3.Y6A.U_U3

set_option autoImplicit false

namespace Collatz.Buchi.R3.Y6A

universe u

/-- Theorem `Y6A.y6a` (`y6a_stmt`). -/
theorem y6a : y6a_stmt.{u} := I.main

/-- The form without the lower bound `B ≥ 2` (`y6a_anyB_stmt`). -/
theorem y6a_anyB : y6a_anyB_stmt.{u} := I.main_anyB

/-- Corollary: bases `2^e` (`y6a_pow2_stmt`). -/
theorem y6a_pow2 : y6a_pow2_stmt.{u} := y6a_pow2_of_y6a y6a

/-- Corollary: bases not divisible by 3 that are not powers of 2 (`y6a_nonpow2_stmt`). -/
theorem y6a_nonpow2 : y6a_nonpow2_stmt.{u} := y6a_nonpow2_of_y6a y6a

end Collatz.Buchi.R3.Y6A
