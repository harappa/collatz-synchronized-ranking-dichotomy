/-
Implementation of the module `U_K3` of `SRUp` and `SRUp.rho*_eq`.
The shared definitions are in `Defs.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Defs
import CollatzProof.Buchi.R3.SRUp.U_K1
import CollatzProof.Buchi.R3.SRUp.U_K2a
import CollatzProof.Buchi.R3.SRUp.U_CH
import CollatzProof.Buchi.R3.SRUp.U_RH

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## U_K3 -/

/-- $\log(4/3) > 2/11$ (so that $\delta = 1/m < \tfrac12\log\tfrac43$ for $m \ge 11$). -/
theorem log_four_thirds_gt : (2 / 11 : ℝ) < Real.log (4 / 3) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  have : (1 : ℝ) - (4 / 3)⁻¹ = 1 / 4 := by norm_num
  linarith

theorem assembly3 (c : ℕ → ℝ) (hc : WindowBound c) :
    ∀ N : ℕ, hatN 11 ≤ N → c N ≤ srC * (N : ℝ) ^ (-cT) * Real.log (N : ℝ) ^ (4 * cT) := by
  intro N hN
  obtain ⟨m, hm11, hmN, hNm⟩ := pick_window 11 N (by norm_num) hN
  have hm1 : 1 ≤ m := by omega
  have hmR : (11 : ℝ) ≤ m := by exact_mod_cast hm11
  have hm0 : (0 : ℝ) < m := by linarith
  set δ : ℝ := 1 / (m : ℝ) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < Real.log (4 / 3) / 2 := by
    have := log_four_thirds_gt
    have : δ ≤ 1 / 11 := by rw [hδ]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmR
    linarith
  have hD : 1 / δ ≤ ((m : ℕ) : ℝ) := by rw [hδ, one_div_one_div]
  have hcN := hc N m δ m hm1 hδ0 hδ1 hD ((sr_m1 m hm11).trans hmN)
  have htail := (sr_tail (m + 1) δ hδ0.le).2 lam0 lam0_pos.le
  have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast] at htail
  rw [mgf_lam0] at htail
  have hc0 := cT_pos
  have hl0 := lam0_pos
  -- (e^{λ0 δ} 2^{-c})^{m+1} ≤ e^{2λ0} 2^{-c(m+1)}
  have hexp : Real.exp (lam0 * δ) ^ (m + 1) ≤ Real.exp (2 * lam0) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : ((m + 1 : ℕ) : ℝ) * (lam0 * δ) = lam0 * (((m : ℝ) + 1) / m) := by
      rw [hδ]; push_cast; field_simp
    rw [this]
    have : ((m : ℝ) + 1) / m ≤ 2 := by rw [div_le_iff₀ hm0]; linarith
    nlinarith
  have h2c : ((2 : ℝ) ^ (-cT)) ^ (m + 1) = ((2 : ℝ) ^ (m + 1)) ^ (-cT) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans (Nat.one_le_two_pow.trans (two_pow_le_hatN m hm1)) hmN
    exact_mod_cast this
  have hP : (0 : ℝ) < 2 * ((m : ℝ) + 2) ^ 4 := by positivity
  have h3 : (N : ℝ) < 2 * ((m : ℝ) + 2) ^ 4 * (2 : ℝ) ^ (m + 1) := by
    have := lt_of_lt_of_le hNm (hatN_succ_le m)
    exact_mod_cast this
  have h4 : (N : ℝ) / (2 * ((m : ℝ) + 2) ^ 4) < (2 : ℝ) ^ (m + 1) := by
    rw [div_lt_iff₀ hP]; linarith
  have h5 : ((2 : ℝ) ^ (m + 1)) ^ (-cT) ≤ ((N : ℝ) / (2 * ((m : ℝ) + 2) ^ 4)) ^ (-cT) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h4.le (by linarith)
  have h6 : ((N : ℝ) / (2 * ((m : ℝ) + 2) ^ 4)) ^ (-cT) = (N : ℝ) ^ (-cT) * (2 * ((m : ℝ) + 2) ^ 4) ^ cT := by
    rw [Real.div_rpow hNpos.le hP.le, Real.rpow_neg hP.le]
    field_simp
  -- m + 2 ≤ (2/ln 2) log N
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : (m : ℝ) * Real.log 2 ≤ Real.log N := by
    have h2m : ((2 : ℝ) ^ m) ≤ N := by
      have := (two_pow_le_hatN m hm1).trans hmN
      exact_mod_cast this
    have := Real.log_le_log (by positivity) h2m
    rwa [Real.log_pow] at this
  have hm2 : (m : ℝ) + 2 ≤ 2 / Real.log 2 * Real.log N := by
    have : 2 / Real.log 2 * Real.log N ≥ 2 / Real.log 2 * ((m : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogN (by positivity)
    have e : 2 / Real.log 2 * ((m : ℝ) * Real.log 2) = 2 * m := by field_simp
    linarith
  have hlogN0 : 0 ≤ Real.log N := by
    have : (0 : ℝ) ≤ (m : ℝ) * Real.log 2 := by positivity
    linarith
  have h7 : (2 * ((m : ℝ) + 2) ^ 4) ^ cT ≤ (2 : ℝ) ^ cT * (2 / Real.log 2) ^ (4 * cT) * Real.log N ^ (4 * cT) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.mul_rpow (by positivity) hlogN0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    rw [mul_comm (4 : ℝ) cT, Real.rpow_mul (by positivity), Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num : (0 : ℝ) ≤ 4)
    exact Real.rpow_le_rpow (by positivity) hm2 hc0.le
  have hA : (0 : ℝ) ≤ Real.exp (lam0 * δ) ^ (m + 1) := by positivity
  calc c N ≤ (Real.exp (lam0 * δ) * (2 : ℝ) ^ (-cT)) ^ (m + 1) := hcN.trans htail
    _ = Real.exp (lam0 * δ) ^ (m + 1) * ((2 : ℝ) ^ (m + 1)) ^ (-cT) := by rw [mul_pow, h2c]
    _ ≤ Real.exp (2 * lam0) * (((N : ℝ) / (2 * ((m : ℝ) + 2) ^ 4)) ^ (-cT)) :=
        mul_le_mul hexp h5 (by positivity) (by positivity)
    _ = Real.exp (2 * lam0) * ((N : ℝ) ^ (-cT) * (2 * ((m : ℝ) + 2) ^ 4) ^ cT) := by rw [h6]
    _ ≤ Real.exp (2 * lam0) * ((N : ℝ) ^ (-cT) *
          ((2 : ℝ) ^ cT * (2 / Real.log 2) ^ (4 * cT) * Real.log N ^ (4 * cT))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = srC * (N : ℝ) ^ (-cT) * Real.log (N : ℝ) ^ (4 * cT) := by unfold srC; ring

theorem srC_pos : 0 < srC := by
  unfold srC
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

end Collatz.Buchi.R3.SRUp
