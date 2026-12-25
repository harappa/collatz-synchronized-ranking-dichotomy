/-
An implementation of module `U_K4`.
Kernel evaluation (`decide +kernel`, 12 intervals × 486 codes, numbers 17496–23327). No evaluation outside the kernel is used.
-/
import CollatzProof.Buchi.R3.Z01b.Defs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

theorem okK4 : ∀ j, j < 12 → okRange certTable (486 * (36 + j)) 486 = true := by
  intro j hj
  interval_cases j <;> decide +kernel

end Collatz.Buchi.R3.Z01b
