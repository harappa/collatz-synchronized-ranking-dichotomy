import CollatzProof.Buchi.R3.F56.Asm5
import CollatzProof.Buchi.R3.F56.Asm6
import CollatzProof.Buchi.R3.F56.UG
import CollatzProof.Buchi.R3.F56.UH
import CollatzProof.Buchi.R3.F56.UI

/-!
# Assembly of the results on the return map and on most-significant-digit alignment

Proves the statements of `Statements.lean` from the proofs in `UA.lean`–`UI.lean`, the assemblies (`thm1_assembly`, `thm0_assembly`,
`btopGen_assembly`, `wtop_assembly`), and the implications between statements inside `Statements.lean`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F56

open Collatz.Buchi

universe u v

/-- `thm1_stmt` (odd bases, any `D` containing one class). -/
theorem thm1 : thm1_stmt.{u} := by
  intro τ _ k hk3 hko R N hN htrans hwf D c d0 hc hd0 hD
  exact thm1_assembly hk3 hko hN htrans hwf hc hd0 hD

/-- `thm0_stmt` (every base `k ≥ 2`). -/
theorem thm0 : thm0_stmt.{u} := by
  intro τ _ k hk R N hN htrans hwf D c hc hper _ h0
  exact thm0_assembly hk hN htrans hwf hc hper h0

/-- `btopGen_stmt`, the widened most-significant-digit form (every base `k ≥ 2`, no transitivity). -/
theorem btopGen : btopGen_stmt.{u} := by
  intro σ _ k hk R A hA hwf D c d0 hD
  exact btopGen_assembly hk hA hwf hD

/-- `wtop_stmt` (the most-significant-digit form of `thm:window`, every base `k ≥ 2`). -/
theorem wtop : wtop_stmt.{u} := by
  intro σ _ k hk R A hA htrans hwf B r hr
  exact wtop_assembly hk hA htrans hwf B r hr

/-- `btop_stmt` (every base `k ≥ 2`). -/
theorem btop : btop_stmt.{u} := btop_of_btopGen btopGen descHD

/-- `q4evenTop_stmt`, the widened most-significant-digit form of the even-numbers result (relies on `btopGen_stmt`). -/
theorem q4evenTop : q4evenTop_stmt.{u} := q4evenTop_of_btopGen btopGen descHD

/-- `q4evenTop_paper_stmt`, the restricted form (bases that are not powers of 2, `D` automatic in base `k`). -/
theorem q4evenTop_paper : q4evenTop_paper_stmt.{u, v} := q4evenTop_paper_of q4evenTop

/-- `q4even_stmt`, the strong form of the even-numbers result (without automaticity of `D`). -/
theorem q4even : q4even_stmt.{u} := q4even_of_thm12 thm1 thm2 descHD

/-- `q4even_paper_stmt`, the original statement of the even-numbers result. -/
theorem q4even_paper : q4even_paper_stmt.{u, v} := q4even_paper_of q4even

/-- `q4evenBdd_stmt`: the part of the even-numbers result for bases `2^e` that is reached by the proofs here. -/
theorem q4evenBdd : q4evenBdd_stmt.{u} := q4evenBdd_of_thm0 thm0

end Collatz.Buchi.R3.F56
