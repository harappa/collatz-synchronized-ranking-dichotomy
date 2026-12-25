import CollatzProof.Buchi.R3.ChainDio.U_Mir

/-!
# The mirror lemmas (`ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`, the mirror corollary) bundled with the base theorem `TransCh.transCh`

Statements: `R3/TransCh/Statements.lean` (base: `transCh_stmt`, hypothesis `MatveevCor23Hyp`, the form used is `matveev23_stmt`) and
`R3/ChainDio/Statements.lean` (`chainDioInhP_stmt`, `gP_mono_stmt`, `chainDioInhP_cell_stmt`, `chain3TP_stmt`,
`chain23P_stmt`, `transChMirror_stmt`). The seven statements are equivalent to the written proof,
and the transcription of Matveev (2000) Cor. 2.3 is nowhere stronger than the source (`matveev23_stmt` follows from it).

The implementation has 19 modules: base `TransCh/U_ChainA`, `U_ChainB`, `U_Count`, `U_Tools`, `U_Exc`, `U_Core`, `U_Mat23`, `U_TransCh`;
mirror lemmas `ChainDio/U_DioA`, `U_DioB`, `U_DioC`, `U_P3core`, `U_P23core`, `U_Rate`, `U_3TC`, `U_23C`, `U_3T`, `U_23`, `U_Mir`.


**External input**: Matveev (2000) Cor. 2.3 is not proved; it is stated explicitly as the hypothesis `MatveevCor23Hyp`. `chainDioInhP_stmt`,
`chain3TP_stmt`, `chain23P_stmt`, `transChMirror_stmt` all have the form `MatveevCor23Hyp → …`, so if the transcription were stronger than the
source (false), they would be vacuously true; hence the check of the transcription. Theorem `TransCh.transCh` (`transCh_stmt`) does not depend on Matveev.

**Differences between the written proof route and the Lean route** (same conclusions): `p3_exact` does not use the LTE step of the written proof (the second disjunct
holds in every case, by slack in the constants). The counting of step 4 uses `block_count` instead of intervals. The rates $\varphi'$, $\varphi''$ are
shown with the bound $C t^{3/4}$, coarser than the written proof's $O(\kappa_0\sqrt t\log t)$ (the statements require only nonnegativity and $\varphi/t \to 0$).
`dioP_dist` uses a case split that needs only $\ln 2 \ge 1/2$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.ChainDio

open Collatz.Buchi Collatz.Buchi.R3.TransCh

theorem transCh_thm : transCh_stmt := transCh
theorem matveev23_thm : matveev23_stmt := matveev23
theorem chainDioInhP_thm : chainDioInhP_stmt := chainDioInhP
theorem gP_mono_thm : gP_mono_stmt := gP_mono
theorem chainDioInhP_cell_thm : chainDioInhP_cell_stmt := chainDioInhP_cell
theorem chain3TP_thm : chain3TP_stmt := chain3TP
theorem chain23P_thm : chain23P_stmt := chain23P
theorem transChMirror_thm : transChMirror_stmt := transChMirror

end Collatz.Buchi.R3.ChainDio
