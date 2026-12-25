/-
The module `U_H1B` of `R3/R5E`.
The measure form of `r5H_1_stmt` has the same statement as `r5H1M` of `R5N`,
so only a wrapper of it is placed here.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5N.U_BR4A

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

/-- `r5H_1_stmt` (the same statement as `R5N.r5H1M`). -/
theorem r5H_1_thm : r5H_1_stmt := R5N.r5H1M

end Collatz.Buchi.R3.R5E
