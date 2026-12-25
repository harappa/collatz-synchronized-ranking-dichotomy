/-
Implementation of the module `U_K1` of `SRUp` and `SRUp.rho*_eq`.
The shared definitions are in `Defs.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Defs
import CollatzProof.Buchi.R3.SRUp.U_MM
import CollatzProof.Buchi.R3.SRUp.U_CD

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## U_K1 -/

/-- For $m \ge 11$, $m(3/4)^m \le 11(3/4)^{11}$ (decreasing for $m \ge 4$). -/
theorem mul_three_quarter_pow_le (m : ℕ) (hm : 11 ≤ m) :
    (m : ℝ) * (3 / 4 : ℝ) ^ m ≤ 11 * (3 / 4 : ℝ) ^ 11 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (11 : ℝ) ≤ k := by exact_mod_cast hk
    have hp : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ k := by positivity
    calc ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (k + 1) = (3 / 4) * ((k : ℝ) + 1) * (3 / 4 : ℝ) ^ k := by
          push_cast; ring
      _ ≤ (k : ℝ) * (3 / 4 : ℝ) ^ k := by nlinarith
      _ ≤ 11 * (3 / 4 : ℝ) ^ 11 := ih

/-- The inequality $g(m) \le 1$ with denominators cleared: for $m \ge 11$, $V^2(2(em1.5^m + 1) + 2) \le m(m+1)^32^m$. -/
theorem srV_sq_le (m : ℕ) (hm : 11 ≤ m) :
    ((srV m : ℕ) : ℝ) ^ 2 * (2 * (Real.exp 1 * (m : ℝ) * (3 / 2 : ℝ) ^ m + 1) + 2) ≤
      (m : ℝ) * ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ m := by
  have hmR : (11 : ℝ) ≤ m := by exact_mod_cast hm
  have hV : ((srV m : ℕ) : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 := by
    have hdiv : srV m * 2 ≤ (m + 1) * (m + 2) := by unfold srV; exact Nat.div_mul_le_self _ _
    have : ((srV m : ℕ) : ℝ) * 2 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by exact_mod_cast hdiv
    linarith
  have hV2 : ((srV m : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) ^ 2 / 4 := by
    calc ((srV m : ℕ) : ℝ) ^ 2 ≤ (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hV 2
      _ = ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) ^ 2 / 4 := by ring
  set P : ℝ := (2 : ℝ) ^ m with hP
  have hP0 : 0 < P := by positivity
  set t : ℝ := (m : ℝ) * (3 / 4 : ℝ) ^ m with ht
  set u : ℝ := (1 / 2 : ℝ) ^ m with hu
  have h15 : (3 / 2 : ℝ) ^ m = (3 / 4 : ℝ) ^ m * P := by rw [hP, ← mul_pow]; norm_num
  have hone : (1 : ℝ) = u * P := by rw [hu, hP, ← mul_pow]; norm_num
  have ht1 : t ≤ 11 * (3 / 4 : ℝ) ^ 11 := mul_three_quarter_pow_le m hm
  have ht0 : 0 ≤ t := by positivity
  have hu1 : u ≤ 1 / 2048 := by
    rw [hu]
    calc (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 11 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      _ = 1 / 2048 := by norm_num
  have he : Real.exp 1 < 272 / 100 := by
    have := Real.exp_one_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hk : Real.exp 1 * t / 2 + u ≤ 633 / 1000 := by
    have h1 : Real.exp 1 * t ≤ 272 / 100 * (11 * (3 / 4 : ℝ) ^ 11) := by
      apply mul_le_mul he.le ht1 ht0 (by norm_num)
    have h2 : (272 / 100 : ℝ) * (11 * (3 / 4 : ℝ) ^ 11) / 2 + 1 / 2048 ≤ 633 / 1000 := by norm_num
    linarith
  have hq : (633 / 1000 : ℝ) * ((m : ℝ) + 2) ^ 2 ≤ (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
  have hrw : 2 * (Real.exp 1 * (m : ℝ) * (3 / 2 : ℝ) ^ m + 1) + 2 = 4 * P * (Real.exp 1 * t / 2 + u) := by
    rw [h15, ht]
    have : (2 : ℝ) * 1 + 2 = 4 * (u * P) := by rw [← hone]; norm_num
    linarith [this]
  rw [hrw]
  have hA : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by positivity
  calc ((srV m : ℕ) : ℝ) ^ 2 * (4 * P * (Real.exp 1 * t / 2 + u))
      ≤ ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) ^ 2 / 4 * (4 * P * (633 / 1000)) := by
        apply mul_le_mul hV2 _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left hk (by positivity)
    _ = ((m : ℝ) + 1) ^ 2 * P * ((633 / 1000 : ℝ) * ((m : ℝ) + 2) ^ 2) := by ring
    _ ≤ ((m : ℝ) + 1) ^ 2 * P * ((m : ℝ) * ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (m : ℝ) * ((m : ℝ) + 1) ^ 3 * P := by ring

/-- With $\delta = 1/m$ and $D = m$, $H \le em1.5^m + 1$ (`sr_H_le`, $(e^{1/m})^m = e$). -/
theorem srH_le_m1 (m : ℕ) (hm : 1 ≤ m) :
    (srH m (1 / (m : ℝ)) m : ℝ) ≤ Real.exp 1 * (m : ℝ) * (3 / 2 : ℝ) ^ m + 1 := by
  have h := sr_H_le m (1 / (m : ℝ)) m (by positivity)
  have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have e : ((3 / 2 : ℝ) * Real.exp (1 / (m : ℝ))) ^ m = (3 / 2 : ℝ) ^ m * Real.exp 1 := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_one_div_cancel hm0]
  rw [e] at h
  linarith

theorem sr_m1 : sr_m1_stmt := by
  intro m hm
  have hm1 : 1 ≤ m := by omega
  apply (sr_bound_le m _).trans
  unfold srBoundCoarse hatN
  have hH := srH_le_m1 m hm1
  have hS := srV_sq_le m hm
  have hreal : ((srV m : ℕ) : ℝ) ^ 2 * (2 * (srH m (1 / (m : ℝ)) m : ℝ) + 2) ≤
      (m : ℝ) * ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ m := by
    refine le_trans ?_ hS
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hnat : srV m ^ 2 * (2 * srH m (1 / (m : ℝ)) m + 2) ≤ m * (m + 1) ^ 3 * 2 ^ m := by
    have : ((srV m ^ 2 * (2 * srH m (1 / (m : ℝ)) m + 2) : ℕ) : ℝ) ≤ ((m * (m + 1) ^ 3 * 2 ^ m : ℕ) : ℝ) := by
      push_cast; exact hreal
    exact_mod_cast this
  nlinarith

end Collatz.Buchi.R3.SRUp
