/-
Implementation of the module `U_RH` of `SRUp` and `SRUp.rho*_eq`.
The statements are in `Statements.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Statements
import CollatzProof.Buchi.R3.LexMax.Main

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology



namespace URH

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
theorem log32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
theorem log32_eq : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
theorem log32_lt : Real.log (3 / 2) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)

/-- $p = \log_3 2$. -/
theorem p_eq : Real.logb 3 2 = Real.log 2 / Real.log 3 := rfl

theorem p_pos : 0 < Real.logb 3 2 := by rw [p_eq]; exact div_pos log2_pos log3_pos

theorem one_sub_p : 1 - Real.logb 3 2 = Real.log (3 / 2) / Real.log 3 := by
  rw [p_eq, log32_eq]; field_simp

theorem one_sub_p_pos : 0 < 1 - Real.logb 3 2 := by
  rw [one_sub_p]; exact div_pos log32_pos log3_pos

theorem three_rpow_p : (3 : ℝ) ^ Real.logb 3 2 = 2 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

theorem p_div : Real.logb 3 2 / (1 - Real.logb 3 2) = Real.log 2 / Real.log (3 / 2) := by
  rw [one_sub_p, p_eq]; field_simp [log3_pos.ne', log32_pos.ne']

end URH

open URH

/-- $\lambda_0 > 0$. -/
theorem lam0_pos : 0 < lam0 := by
  unfold lam0
  apply Real.logb_pos (by norm_num)
  rw [one_lt_div log32_pos]
  exact log32_lt

/-- $3^{\lambda_0} = \ln 2/\ln 1.5$. -/
theorem three_rpow_lam0 : (3 : ℝ) ^ lam0 = Real.log 2 / Real.log (3 / 2) :=
  Real.rpow_logb (by norm_num) (by norm_num) (div_pos log2_pos log32_pos)

/-- $\mathrm{mgf}(\lambda) = 2^{-\lambda}(1 + 3^\lambda)/2$. -/
theorem mgf_eq (l : ℝ) : mgf l = (2 : ℝ) ^ (-l) * (1 + (3 : ℝ) ^ l) / 2 := by
  unfold mgf
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
    Real.rpow_neg (by norm_num)]
  have h2 : (0 : ℝ) < 2 ^ l := Real.rpow_pos_of_pos (by norm_num) l
  field_simp
  ring

/-- $2^{-c} = \tfrac12p^{-p}(1-p)^{-(1-p)}$. -/
theorem two_rpow_neg_cT :
    (2 : ℝ) ^ (-cT) = (1 / 2) * (Real.logb 3 2) ^ (-(Real.logb 3 2)) *
      (1 - Real.logb 3 2) ^ (-(1 - Real.logb 3 2)) := by
  set p := Real.logb 3 2 with hp
  have hp0 : 0 < p := p_pos
  have hq0 : 0 < 1 - p := one_sub_p_pos
  have e : -cT = -1 + (Real.logb 2 p * (-p)) + (Real.logb 2 (1 - p) * (-(1 - p))) := by
    unfold cT binEnt; rw [← hp]; ring
  rw [e, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hp0,
    Real.rpow_logb (by norm_num) (by norm_num) hq0, Real.rpow_neg_one]
  ring

/-- $2^{-c} \le \mathrm{mgf}(\lambda)$ for every real $\lambda$. -/
theorem mgf_ge (l : ℝ) : (2 : ℝ) ^ (-cT) ≤ mgf l := by
  set p := Real.logb 3 2 with hp
  have hp0 : 0 < p := p_pos
  have hq0 : 0 < 1 - p := one_sub_p_pos
  have h3l : (0 : ℝ) < 3 ^ l := Real.rpow_pos_of_pos (by norm_num) l
  have amgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - p) (w₂ := p) (p₁ := 1 / (1 - p))
    (p₂ := 3 ^ l / p) hq0.le hp0.le (by positivity) (by positivity) (by ring)
  have rhs : (1 - p) * (1 / (1 - p)) + p * (3 ^ l / p) = 1 + 3 ^ l := by field_simp
  have lhs : (1 / (1 - p)) ^ (1 - p) * (3 ^ l / p) ^ p =
      (1 - p) ^ (-(1 - p)) * p ^ (-p) * 2 ^ l := by
    rw [Real.div_rpow h3l.le hp0.le, one_div, Real.inv_rpow hq0.le, ← Real.rpow_mul (by norm_num),
      mul_comm l p, Real.rpow_mul (by norm_num), three_rpow_p, Real.rpow_neg hq0.le, Real.rpow_neg hp0.le]
    ring
  rw [rhs, lhs] at amgm
  rw [mgf_eq, two_rpow_neg_cT, ← hp]
  have h2l : (2 : ℝ) ^ (-l) * 2 ^ l = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have h2pos : (0 : ℝ) < 2 ^ (-l) := Real.rpow_pos_of_pos (by norm_num) _
  calc 1 / 2 * p ^ (-p) * (1 - p) ^ (-(1 - p))
      = 2 ^ (-l) * ((1 - p) ^ (-(1 - p)) * p ^ (-p) * 2 ^ l) / 2 := by
        rw [show 2 ^ (-l) * ((1 - p) ^ (-(1 - p)) * p ^ (-p) * 2 ^ l) =
          (2 ^ (-l) * 2 ^ l) * ((1 - p) ^ (-(1 - p)) * p ^ (-p)) by ring, h2l]
        ring
    _ ≤ 2 ^ (-l) * (1 + 3 ^ l) / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left amgm h2pos.le

/-- $\mathrm{mgf}(\lambda_0) = 2^{-c}$. -/
theorem mgf_lam0 : mgf lam0 = (2 : ℝ) ^ (-cT) := by
  set p := Real.logb 3 2 with hp
  have hp0 : 0 < p := p_pos
  have hq0 : 0 < 1 - p := one_sub_p_pos
  have h3 : (3 : ℝ) ^ lam0 = p / (1 - p) := by rw [three_rpow_lam0, hp, p_div]
  have h2 : (2 : ℝ) ^ lam0 = (p / (1 - p)) ^ p := by
    rw [← h3, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), three_rpow_p]
  rw [mgf_eq, two_rpow_neg_cT, ← hp, h3, Real.rpow_neg (by norm_num), h2, Real.div_rpow hp0.le hq0.le,
    Real.rpow_neg hp0.le, Real.rpow_neg hq0.le]
  have hpp : (0 : ℝ) < p ^ p := Real.rpow_pos_of_pos hp0 p
  have hqq : (0 : ℝ) < (1 - p) ^ p := Real.rpow_pos_of_pos hq0 p
  have hq1 : (1 - p) ^ (1 - p) * (1 - p) ^ p = 1 - p := by
    rw [← Real.rpow_add hq0]; simp
  have hqq1 : (0 : ℝ) < (1 - p) ^ (1 - p) := Real.rpow_pos_of_pos hq0 _
  field_simp
  rw [show 1 - p + p = 1 by ring, mul_one, mul_comm]
  exact hq1

theorem rho_eq : rho_eq_stmt := ⟨lam0_pos, mgf_lam0, mgf_ge⟩

/-! ## The part U_RB -/

theorem rhoStar_eq : rhoStar_eq_stmt := by
  unfold rhoStar_eq_stmt rhoStar
  apply le_antisymm
  · have hbdd : BddBelow (mgf '' Set.Ioi 0) := ⟨2 ^ (-cT), by rintro _ ⟨l, -, rfl⟩; exact mgf_ge l⟩
    rw [← mgf_lam0]
    exact csInf_le hbdd ⟨lam0, lam0_pos, rfl⟩
  · refine le_csInf (show (mgf '' Set.Ioi (0 : ℝ)).Nonempty from ⟨mgf 1, 1, by norm_num, rfl⟩) ?_
    rintro _ ⟨l, -, rfl⟩
    exact mgf_ge l

namespace URH

theorem logb4_two_rpow (x : ℝ) : Real.logb 4 ((2 : ℝ) ^ x) = x / 2 := by
  unfold Real.logb
  rw [Real.log_rpow (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have := log2_pos
  field_simp
  push_cast
  ring

end URH

theorem rho_logb4 : rho_logb4_stmt := by
  unfold rho_logb4_stmt
  rw [show rhoStar = (2 : ℝ) ^ (-cT) from rhoStar_eq, one_div, ← Real.rpow_neg (by norm_num), neg_neg,
    URH.logb4_two_rpow]

theorem lexmax_cor_half : lexmax_cor_half_stmt := by
  intro ε hε
  obtain ⟨N0, h⟩ := lexmax_cor_thm lam0 lam0_pos ε hε
  refine ⟨N0, fun N hN => ?_⟩
  have := h N hN
  rw [mgf_lam0, URH.logb4_two_rpow] at this
  convert this using 2
  ring

theorem cT_gt : cT_gt_stmt := by
  unfold cT_gt_stmt
  have h1 := (rho_half_thm).2
  have h2 := mgf_ge (1 / 2)
  have h3 : ((2 : ℝ) ^ (-cT)) ^ 20 < 1 / 2 :=
    lt_of_le_of_lt (pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num) _).le h2 20) h1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h3
  have h4 : (2 : ℝ) ^ (-cT * ((20 : ℕ) : ℝ)) < (2 : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; norm_num at h3 ⊢; exact h3
  rw [Real.rpow_lt_rpow_left_iff (by norm_num)] at h4
  push_cast at h4
  linarith

theorem cT_pos : 0 < cT := by
  have := cT_gt
  unfold cT_gt_stmt at this
  linarith

end Collatz.Buchi.R3.SRUp
