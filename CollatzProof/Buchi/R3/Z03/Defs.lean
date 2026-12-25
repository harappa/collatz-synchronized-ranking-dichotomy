/-
Definitions shared by the modules of `R3/Z03` (theorem `Z03.z03skPrime_stmt`).
-/
import CollatzProof.Buchi.R3.Z03.Statements
import CollatzProof.Buchi.AutoWFOdd
import Mathlib.ModelTheory.Semantics

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z03

open Collatz.Buchi

/-- `a_i = 3^i 2^{k-i}` (`i : Fin k`, `i = 0, …, k-1`; instead of the written proof's `j_i = (i-1)P`, `j_i = i` and `K = k`). -/
def famA (k : ℕ) (i : Fin k) : ℕ := 3 ^ (i : ℕ) * 2 ^ (k - i)

/-- `b_i = a_i - 1`. -/
def famB (k : ℕ) (i : Fin k) : ℕ := famA k i - 1

end Collatz.Buchi.R3.Z03
