import CollatzProof.Buchi.R3.H7.U_2S
import CollatzProof.Buchi.R3.H7.U_3K

/-!
# Assembly of `H7`

The forms for base $2^e$ (`*_pow2`) and for every base $k \ge 2$ (`*_all`) of the theorem `thm2sharp`, the corollary `cor2sharp`, the theorem `thm3k` and the
corollary `cor3k`. This file itself contains no `sorry`; it is `sorry`-free when the upstream modules (`U_R`, `U_L`, `U_W`, `U_T`, `U_B0`, `U_CL`) are.
The imports are those of the implementation modules `U_…`.

* The every-base forms are the statements of `F12` with `NotPowTwo k` replaced by `2 ≤ k` (`Statements.lean`).
* The base-$2^e$ forms follow from the every-base forms by monotonicity (`*_base_mono`). The forms for bases that are not powers of 2 are already given by the
  theorems of `F12` (`F12.thm2sharp`, `F12.thm3k`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H7

open Collatz.Buchi Collatz.Buchi.R3.F12

universe u

/-- The corollary `cor2sharp` (every base $k \ge 2$). -/
theorem cor2sharp_all : cor2sharp_all_stmt.{u} := cor2sharp_of_thm2sharp_base @thm2sharp_all

/-- The theorem `thm2sharp` (base $2^e$). -/
theorem thm2sharp_pow2 : thm2sharp_pow2_stmt.{u} :=
  thm2sharp_base_mono (fun _ h => PowTwoBase.two_le h) @thm2sharp_all

/-- The corollary `cor2sharp` (base $2^e$). -/
theorem cor2sharp_pow2 : cor2sharp_pow2_stmt.{u} :=
  cor2sharp_base_mono (fun _ h => PowTwoBase.two_le h) @cor2sharp_all

/-- The theorem `thm3k` (base $2^e$). -/
theorem thm3k_pow2 : thm3k_pow2_stmt.{u} :=
  thm3k_base_mono (fun _ h => PowTwoBase.two_le h) @thm3k_all

/-- Corollary `cor3k` (every base $k \ge 2$): first half, sum form, each form, $M_{\mathrm{full}}$ (sum), $M_{\mathrm{full}}$ (each), theorem A form. -/
theorem cor3k_all :
    cor3k_disj_all_stmt.{u} ∧ cor3k_auto_all_stmt.{u} ∧ cor3k_each_all_stmt.{u} ∧
      cor3k_Mfull_all_stmt.{u} ∧ cor3k_Mfull_each_all_stmt.{u} ∧ thmA_base.{u} (fun k => 2 ≤ k) :=
  all_of_thm3k_base @thm3k_all

/-- The corollary `cor3k` (base $2^e$). -/
theorem cor3k_pow2 :
    cor3k_disj_pow2_stmt.{u} ∧ cor3k_auto_pow2_stmt.{u} ∧ cor3k_each_pow2_stmt.{u} ∧
      cor3k_Mfull_pow2_stmt.{u} ∧ cor3k_Mfull_each_pow2_stmt.{u} ∧ thmA_base.{u} PowTwoBase :=
  all_of_thm3k_base @thm3k_pow2

/-- Check: the every-base form is equivalent to (the theorem of `F12` for bases that are not powers of 2 ∧ the base-$2^e$ form), and both are obtained. -/
example : thm2sharp_stmt.{u} ∧ thm2sharp_pow2_stmt.{u} := thm2sharp_all_iff.mp @thm2sharp_all
example : thm3k_stmt.{u} ∧ thm3k_pow2_stmt.{u} := thm3k_all_iff.mp @thm3k_all

end Collatz.Buchi.R3.H7
