import CollatzProof.Buchi.R3.Q5UB.U_COUNTa
import CollatzProof.Buchi.R3.Q5UB.NotOptFull

/-!
# The bundle of `R3/Q5UB` (upper bounds for Q5: propositions 1, 2, the order of the levels, Q5UB, `Q5UB.q5usual`, the example $f$)

The statements are in `R3/Q5UB/Statements.lean` (17 `_stmt`s) and `R3/Q5UB/NotOptFull.lean` (`exF_notopt_full_stmt`, equivalent to the written proof).
The statement `exF_notopt` lacks the descent at every step; this is remedied in `NotOptFull.lean`.


The implementation has 12 modules: `U_TERRAS`, `U_AFF`, `U_COUNTa`, `U_GRAPH`, `U_FALL`, `U_SPECa`, `U_SPECb`,
`U_WSUM`, `U_COUNTb`, `U_MAIN`, `U_EXFa`, `U_EXFb`.

**Two optional statements, not proved**: `exF_lev_zero_stmt` (the written proof has the numerical check "0 for $n \le 24$"; the statement is strengthened to all $n \ge 2$,
with a proof sketch in the written proof) and `hinv_le_hwalk_stmt` (an observation). They are given as statements only
(no Lean proofs).

**Differences between the written proof and the Lean route** (the conclusions are the same): $h$ is written with spectral radii (`hInv`, `hWalk`), and the bridge to the sums of walk weights is
`spec_growth` (in the form of Fekete and Gelfand). Two steps of the written proof are replaced (in one of them, the walks with $r_n(w) \ge 1/2$ are counted and bounded by
$2^\beta Z_n$; the written proof's Jordan form is replaced by `growth_lt_bound`). Lemma 1 is shortened by `cyl`, `follow_diff`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

theorem lemma1_thm : lemma1_stmt := lemma1
theorem lemma2_thm : lemma2_stmt := lemma2
theorem lev_order_thm : lev_order_stmt := lev_order
theorem levAdm_exists_thm : levAdm_exists_stmt := levAdm_exists
theorem q5ub_thm : q5ub_stmt := q5ub
theorem q5ub_zero_thm : q5ub_zero_stmt := q5ub_zero
theorem q5usual_thm : q5usual_stmt := q5usual
theorem spec_growth_thm : spec_growth_stmt := spec_growth
theorem q5ub_G_thm : q5ub_G_stmt := q5ub_G
theorem q5usual_G_thm : q5usual_G_stmt := q5usual_G
theorem exF_hinv_thm : exF_hinv_stmt := exF_hinv
theorem exF_hwalk_thm : exF_hwalk_stmt := exF_hwalk
theorem exF_hwalk_third_thm : exF_hwalk_third_stmt := exF_hwalk_third
theorem exF_gap_thm : exF_gap_stmt := exF_gap
theorem exF_notopt_thm : exF_notopt_stmt := exF_notopt
theorem exF_notopt_full_thm : exF_notopt_full_stmt := exF_notopt_full

end Collatz.Buchi.R3.Q5UB
