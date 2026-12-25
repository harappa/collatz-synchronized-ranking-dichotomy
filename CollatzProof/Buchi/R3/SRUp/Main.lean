/-
Bundle of `SRUp` and `SRUp.rho*_eq`: the 23 statements of the statement file `Statements.lean` are obtained from the theorems of the implementation modules `U_*`.
There are 15 modules.
-/
import CollatzProof.Buchi.R3.SRUp.U_COR
import CollatzProof.Buchi.R3.SRUp.U_NUM

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

theorem rho_eq_thm : rho_eq_stmt := rho_eq
theorem rhoStar_eq_thm : rhoStar_eq_stmt := rhoStar_eq
theorem rho_logb4_thm : rho_logb4_stmt := rho_logb4
theorem lexmax_cor_half_thm : lexmax_cor_half_stmt := lexmax_cor_half
theorem cT_gt_thm : cT_gt_stmt := cT_gt
theorem sr_order_thm : sr_order_stmt := sr_order
theorem sr_machine_thm : sr_machine_stmt := sr_machine
theorem sr_inO_thm : sr_inO_stmt := sr_inO
theorem sr_H_le_thm : sr_H_le_stmt := sr_H_le
theorem sr_bound_le_thm : sr_bound_le_stmt := sr_bound_le
theorem sr_fail_thm : sr_fail_stmt := sr_fail
theorem sr_tail_thm : sr_tail_stmt := sr_tail
theorem rho_delta_thm : rho_delta_stmt := rho_delta
theorem sr_cor1_thm : sr_cor1_stmt := sr_cor1
theorem sr_cor2_thm : sr_cor2_stmt := sr_cor2
theorem sr_cor3_thm : sr_cor3_stmt := sr_cor3
theorem sr_m1_thm : sr_m1_stmt := sr_m1
theorem sr_cor3_explicit_thm : sr_cor3_explicit_stmt := sr_cor3_explicit
theorem sr_inAff_thm : sr_inAff_stmt := sr_inAff
theorem sr_aff_cor_thm : sr_aff_cor_stmt := sr_aff_cor
theorem cT_num_thm : cT_num_stmt := cT_num
theorem lam0_num_thm : lam0_num_stmt := lam0_num
theorem srC_num_thm : srC_num_stmt := srC_num

end Collatz.Buchi.R3.SRUp
