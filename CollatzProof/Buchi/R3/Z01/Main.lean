/-
Bundle of `Z01L_stmt`, `Z01M_stmt`, `countMon_stmt`, the corollary `Z01I1_stmt` and the corollary `Z02L_stmt`: a barrier for the order on the multisets of
lengths of the output runs of transducers (the Dershowitz–Manna order). The written proof is used in its corrected form.
The statements are in `Statements.lean`. The implementation is in `U_*.lean`.
Each of the five statements is equivalent to the claim of the written proof or stronger. Finiteness of $\Gamma$ is not imposed
(the proofs do not use it). The corollary `Z01I1_stmt` is a stronger form with the hypotheses "runs are bounded" and (L) of the written proof removed. The hypothesis `LeafPos` of `Z02L_stmt` (leaf lengths at least 1) is kept
(the statement is not claimed for leaves of length 0). A note on the level of checking is at the head of `R3/Paper3.lean`.
-/
import CollatzProof.Buchi.R3.Z01.U_MainL
import CollatzProof.Buchi.R3.Z01.U_MMain
import CollatzProof.Buchi.R3.Z01.U_CMI

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

/-- The theorem `Z01L_stmt` (reading from the bottom; the main statement and "even stronger"). -/
theorem z01L : Z01L_stmt := ⟨z01_order_lsb, z01_strong_lsb⟩

/-- The theorem `Z01M_stmt` (reading from the top; the main statement and "even stronger"). -/
theorem z01M : Z01M_stmt := ⟨z01_order_msb, z01_strong_msb⟩

/-- The corollary `Z02L_stmt` (the order on nested multisets, reading both from the bottom and from the top). -/
theorem z02L : Z02L_stmt := z02_both

/-- The conjunction of all five statements (`F36a_stmt`). -/
theorem f36a : F36a_stmt := ⟨z01L, z01M, countMon, z01i1, z02L⟩

end Collatz.Buchi.R3.Z01
