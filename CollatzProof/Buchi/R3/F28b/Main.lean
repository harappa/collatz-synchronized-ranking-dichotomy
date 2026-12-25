/-
Assembly for the method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`): the 17 statements of `Statements.lean` are obtained from the theorems of the modules `U_*`.
The proof is split into 12 modules.
-/
import CollatzProof.Buchi.R3.F28b.U_ShadowX
import CollatzProof.Buchi.R3.F28b.U_Step
import CollatzProof.Buchi.R3.F28b.U_Dense
import CollatzProof.Buchi.R3.F28b.U_AltChain
import CollatzProof.Buchi.R3.F28b.U_DichoB

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

theorem shadowX_thm : shadowX_stmt := shadowX
theorem step_thm : step_stmt := step
theorem dense_thm : dense_stmt := dense
theorem altChainL_thm : altChainL_stmt := altChainL
theorem altChain_thm : altChain_stmt := altChain
theorem altChainR_thm : altChainR_stmt := altChainR
theorem transNot13_thm : transNot13_stmt := transNot13
theorem selfAvoidRB_thm : selfAvoidRB_stmt := selfAvoidRB
theorem runCount_thm : runCount_stmt := runCount
theorem rbBar_thm : rbBar_stmt := rbBar
theorem rbBarOne_thm : rbBarOne_stmt := rbBarOne
theorem dichoA_thm : dichoA_stmt := dichoA
theorem dichoABar_thm : dichoABar_stmt := dichoABar
theorem dichoB_thm : dichoB_stmt := dichoB
theorem noAbsorb_thm : noAbsorb_stmt := noAbsorb
theorem noAbsorb13_thm : noAbsorb13_stmt := noAbsorb13
theorem dichoIff_thm : dichoIff_stmt := dichoIff

end Collatz.Buchi.R3.F28b
