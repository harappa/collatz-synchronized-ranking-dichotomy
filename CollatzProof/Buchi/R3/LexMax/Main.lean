import CollatzProof.Buchi.R3.LexMax.U_L4
import CollatzProof.Buchi.R3.LexMax.U_W3
import CollatzProof.Buchi.R3.LexMax.U_A3b

/-!
# Assembly of LEXMAX, `LexMax.window_lb` and `LexMax.aff_lb*`

The statements are in `R3/LexMax/Statements.lean` and, for the change of statement, in `R3/LexMax/AffPos.lean` (`LexMax.aff_lb*` in the domain of the written proof,
aligned to relations on the positive integers). For `LexMax.aff_lb*`, the `*_pos` forms equivalent to the written proof are the main ones, and
the earlier forms are listed as their corollaries (`aff_lb1_of_pos` etc.; `aff_lb3` is shown separately).

The implementation has 20 modules: `U_B1a`, `U_B1b`, `U_B2`, `U_B3`, `U_B4a`, `U_B4b`, `U_L1`, `U_L3a`, `U_L2`,
`U_L3b`, `U_L4`, `U_W1`, `U_W2`, `U_W3`, `U_A1b`, `U_A1a`, `U_A1c`, `U_A2`,
`U_A3a`, `U_A3b`.

**Two optional statements not yet proved**: `window_rate_stmt` (the lower side of $\rho^{m+O(\log m)}$ in the remark on `LexMax.window_lb`; it depends on a formalization of `LexMax.rho_half`) and
`cstar_lower_H4_stmt` (the lower bound for `cStar`, a corollary of `H4.densS_explicit_stmt`). They are not listed in this assembly.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

theorem lexmax_order_thm : lexmax_order_stmt := lexmax_order
theorem lexmax_machine_thm : lexmax_machine_stmt := lexmax_machine
theorem lexmax_inO_thm : lexmax_inO_stmt := lexmax_inO
theorem lexmax_fail_thm : lexmax_fail_stmt := lexmax_fail
theorem lexmax_tail_thm : lexmax_tail_stmt := lexmax_tail
theorem rho_half_thm : rho_half_stmt := rho_half
theorem lexmax_cor_thm : lexmax_cor_stmt := lexmax_cor
theorem lexmax_cor_num_thm : lexmax_cor_num_stmt := lexmax_cor_num
theorem window_lb_thm : window_lb_stmt := window_lb
theorem window_lb_strong_thm : window_lb_strong_stmt := window_lb_strong
theorem window_ratio_thm : window_ratio_stmt := window_ratio
theorem aff_lb1_pos_thm : aff_lb1_pos_stmt.{0} := aff_lb1_pos
theorem aff_lb2_pos_thm : aff_lb2_pos_stmt.{0} := aff_lb2_pos
theorem aff_lb2_explicit_pos_thm : aff_lb2_explicit_pos_stmt.{0} := aff_lb2_explicit_pos
theorem lexmax_inAff_thm : lexmax_inAff_stmt := lexmax_inAff
theorem aff_lb3_pos_thm : aff_lb3_pos_stmt := aff_lb3_pos
theorem aff_lb1_thm : aff_lb1_stmt.{0} := aff_lb1_of_pos aff_lb1_pos
theorem aff_lb2_thm : aff_lb2_stmt.{0} := aff_lb2_of_pos aff_lb2_pos
theorem aff_lb2_explicit_thm : aff_lb2_explicit_stmt.{0} := aff_lb2_explicit_of_pos aff_lb2_explicit_pos
theorem aff_lb3_thm : aff_lb3_stmt := aff_lb3

end Collatz.Buchi.R3.LexMax
