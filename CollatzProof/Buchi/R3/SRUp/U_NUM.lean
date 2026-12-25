/-
Implementation of the module `U_NUM` of `SRUp` and `SRUp.rho*_eq`.
The statements are in `Statements.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Statements
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

namespace UNUM

/-- Nine digits of $\log(3/4)$ (14 terms of the series of $\log(1 - 1/4)$, error $\le 4^{-15}/(3/4)$). -/
theorem log34_bounds : (-0.2876820737 : ℝ) ≤ Real.log (3 / 4) ∧ Real.log (3 / 4) ≤ -0.2876820710 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 4 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num) 14
  rw [abs_le] at h
  have hS1 : (∑ i ∈ Finset.range 14, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) ≤ 0.2876820724 := by
    norm_num [Finset.sum_range_succ]
  have hS2 : (0.2876820723 : ℝ) ≤ (∑ i ∈ Finset.range 14, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hE : |(1 / 4 : ℝ)| ^ (14 + 1) / (1 - |(1 / 4 : ℝ)|) ≤ 0.0000000013 := by
    rw [abs_of_pos (by norm_num)]; norm_num
  have h1 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  rw [h1] at h
  constructor <;> linarith [h.1, h.2]

/-- Two-sided bounds from the series of $\log(1 - x)$ with 10 terms (general form). -/
theorem log_one_sub_bounds (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    -(∑ i ∈ Finset.range 10, x ^ (i + 1) / ((i : ℝ) + 1)) - x ^ 11 / (1 - x) ≤ Real.log (1 - x) ∧
      Real.log (1 - x) ≤ -(∑ i ∈ Finset.range 10, x ^ (i + 1) / ((i : ℝ) + 1)) + x ^ 11 / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_pos hx0]; exact hx1) 10
  rw [abs_of_pos hx0, abs_le] at h
  constructor <;> linarith [h.1, h.2]

end UNUM

/-- $0.48807 < \lambda_0 < 0.48808$. -/
theorem lam0_num : lam0_num_stmt := by
  unfold lam0_num_stmt lam0 Real.logb
  obtain ⟨a1, a2⟩ := UNUM.log34_bounds
  have l2lo := Real.log_two_gt_d9
  have l2hi := Real.log_two_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h34 : Real.log (3 / 4) = Real.log 3 - Real.log 4 := Real.log_div (by norm_num) (by norm_num)
  have h32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have L3lo : (1.0986122869 : ℝ) ≤ Real.log 3 := by linarith
  have L3hi : Real.log 3 ≤ 1.0986122906 := by linarith
  have L32lo : (0.4054651061 : ℝ) ≤ Real.log (3 / 2) := by linarith
  have L32hi : Real.log (3 / 2) ≤ 0.4054651103 := by linarith
  have h32pos : 0 < Real.log (3 / 2) := by linarith
  have hr1 : (1.7095112 : ℝ) < Real.log 2 / Real.log (3 / 2) := by
    rw [lt_div_iff₀ h32pos]; linarith
  have hr2 : Real.log 2 / Real.log (3 / 2) < 1.7095114 := by
    rw [div_lt_iff₀ h32pos]; linarith
  -- both sides of log r
  obtain ⟨b1, -⟩ := UNUM.log_one_sub_bounds (363111 / 2500000) (by norm_num) (by norm_num)
  obtain ⟨-, b2⟩ := UNUM.log_one_sub_bounds (1452443 / 10000000) (by norm_num) (by norm_num)
  have s1 : (∑ i ∈ Finset.range 10, (363111 / 2500000 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) ≤ 0.1569396988 := by
    norm_num [Finset.sum_range_succ]
  have e1 : (363111 / 2500000 : ℝ) ^ 11 / (1 - 363111 / 2500000) ≤ 0.0000000008 := by norm_num
  have s2 : (0.1569395818 : ℝ) ≤ (∑ i ∈ Finset.range 10, (1452443 / 10000000 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) := by
    norm_num [Finset.sum_range_succ]
  have e2 : (1452443 / 10000000 : ℝ) ^ 11 / (1 - 1452443 / 10000000) ≤ 0.0000000008 := by norm_num
  have lr1 : Real.log (1.7095112 : ℝ) = Real.log (1 - 363111 / 2500000) + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have lr2 : Real.log (1.7095114 : ℝ) = Real.log (1 - 1452443 / 10000000) + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have m1 : Real.log (1.7095112 : ℝ) < Real.log (Real.log 2 / Real.log (3 / 2)) :=
    Real.log_lt_log (by norm_num) hr1
  have m2 : Real.log (Real.log 2 / Real.log (3 / 2)) < Real.log (1.7095114 : ℝ) :=
    Real.log_lt_log (by linarith) hr2
  have L3pos : 0 < Real.log 3 := by linarith
  constructor
  · rw [lt_div_iff₀ L3pos]; linarith
  · rw [div_lt_iff₀ L3pos]; linarith


namespace UNUM2

/-- Two-sided bounds from the series of $\log(1 - x)$ with $n$ terms (general form). -/
theorem log_one_sub_bounds_n (x : ℝ) (n : ℕ) (hx0 : 0 < x) (hx1 : x < 1) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) - x ^ (n + 1) / (1 - x) ≤ Real.log (1 - x) ∧
      Real.log (1 - x) ≤ -(∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) + x ^ (n + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_pos hx0]; exact hx1) n
  rw [abs_of_pos hx0, abs_le] at h
  constructor <;> linarith [h.1, h.2]

end UNUM2

/-- $0.050044 < c < 0.050045$. -/
theorem cT_num : cT_num_stmt := by
  unfold cT_num_stmt cT binEnt
  generalize hp : Real.logb 3 2 = p
  have hp' : p = Real.log 2 / Real.log 3 := by rw [← hp]; rfl
  unfold Real.logb
  obtain ⟨a1, a2⟩ := UNUM.log34_bounds
  have l2lo := Real.log_two_gt_d9
  have l2hi := Real.log_two_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  have h34 : Real.log (3 / 4) = Real.log 3 - Real.log 4 := Real.log_div (by norm_num) (by norm_num)
  have h32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have h83 : Real.log (8 / 3) = Real.log 8 - Real.log 3 := Real.log_div (by norm_num) (by norm_num)
  have L3lo : (1.0986122869 : ℝ) ≤ Real.log 3 := by linarith
  have L3hi : Real.log 3 ≤ 1.0986122906 := by linarith
  have L3pos : 0 < Real.log 3 := by linarith
  have l2pos : 0 < Real.log 2 := by linarith
  -- interval for p
  have hp1 : (0.6309297510 : ℝ) < p := by rw [hp', lt_div_iff₀ L3pos]; linarith
  have hp2 : p < 0.6309297560 := by rw [hp', div_lt_iff₀ L3pos]; linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  -- interval for log p
  obtain ⟨y1, -⟩ := UNUM2.log_one_sub_bounds_n (107210747 / 2000000000) 7 (by norm_num) (by norm_num)
  obtain ⟨-, y2⟩ := UNUM2.log_one_sub_bounds_n (26802683 / 500000000) 7 (by norm_num) (by norm_num)
  have sy1 : (∑ i ∈ Finset.range 7, (107210747 / 2000000000 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) ≤ 0.0550956442 := by
    norm_num [Finset.sum_range_succ]
  have ey1 : (107210747 / 2000000000 : ℝ) ^ (7 + 1) / (1 - 107210747 / 2000000000) ≤ 0.0000000001 := by norm_num
  have sy2 : (0.0550956362 : ℝ) ≤ (∑ i ∈ Finset.range 7, (26802683 / 500000000 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) := by
    norm_num [Finset.sum_range_succ]
  have ey2 : (26802683 / 500000000 : ℝ) ^ (7 + 1) / (1 - 26802683 / 500000000) ≤ 0.0000000001 := by norm_num
  have ly1 : Real.log (1 - 107210747 / 2000000000 : ℝ) = Real.log (3 / 2) + Real.log 0.6309297510 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have ly2 : Real.log (1 - 26802683 / 500000000 : ℝ) = Real.log (3 / 2) + Real.log 0.6309297560 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have mp1 : Real.log 0.6309297510 < Real.log p := Real.log_lt_log (by norm_num) hp1
  have mp2 : Real.log p < Real.log 0.6309297560 := Real.log_lt_log hp0 hp2
  have hlp : Real.log p < 0 := Real.log_neg hp0 (by linarith)
  -- interval for log (1 - p)
  obtain ⟨z1, -⟩ := UNUM2.log_one_sub_bounds_n (1482439 / 93750000) 5 (by norm_num) (by norm_num)
  obtain ⟨-, z2⟩ := UNUM2.log_one_sub_bounds_n (5929751 / 375000000) 5 (by norm_num) (by norm_num)
  have sz1 : (∑ i ∈ Finset.range 5, (1482439 / 93750000 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) ≤ 0.0159390370 := by
    norm_num [Finset.sum_range_succ]
  have ez1 : (1482439 / 93750000 : ℝ) ^ (5 + 1) / (1 - 1482439 / 93750000) ≤ 0.00000000002 := by norm_num
  have sz2 : (0.0159390233 : ℝ) ≤ (∑ i ∈ Finset.range 5, (5929751 / 375000000 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) := by
    norm_num [Finset.sum_range_succ]
  have ez2 : (5929751 / 375000000 : ℝ) ^ (5 + 1) / (1 - 5929751 / 375000000) ≤ 0.00000000002 := by norm_num
  have lz1 : Real.log (1 - 1482439 / 93750000 : ℝ) = Real.log (8 / 3) + Real.log (1 - 0.6309297560) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have lz2 : Real.log (1 - 5929751 / 375000000 : ℝ) = Real.log (8 / 3) + Real.log (1 - 0.6309297510) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have mq1 : Real.log (1 - 0.6309297560) < Real.log (1 - p) := Real.log_lt_log (by norm_num) (by linarith)
  have mq2 : Real.log (1 - p) < Real.log (1 - 0.6309297510) := Real.log_lt_log hq0 (by linarith)
  have hlq : Real.log (1 - p) < 0 := Real.log_neg hq0 (by linarith)
  -- estimate of the product
  have A1 : 0.6309297560 * Real.log p ≤ p * Real.log p := mul_le_mul_of_nonpos_right hp2.le hlp.le
  have A2 : p * Real.log p ≤ 0.6309297510 * Real.log p := mul_le_mul_of_nonpos_right hp1.le hlp.le
  have B1 : (1 - 0.6309297510) * Real.log (1 - p) ≤ (1 - p) * Real.log (1 - p) :=
    mul_le_mul_of_nonpos_right (by linarith) hlq.le
  have B2 : (1 - p) * Real.log (1 - p) ≤ (1 - 0.6309297560) * Real.log (1 - p) :=
    mul_le_mul_of_nonpos_right (by linarith) hlq.le
  have e : 1 - (-(p * (Real.log p / Real.log 2)) - (1 - p) * (Real.log (1 - p) / Real.log 2)) =
      1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 := by ring
  rw [e]
  constructor
  · have key : (0.050044 : ℝ) - 1 < (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 := by
      rw [lt_div_iff₀ l2pos]; linarith
    linarith
  · have key : (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 < (0.050045 : ℝ) - 1 := by
      rw [div_lt_iff₀ l2pos]; linarith
    linarith

/-- $3.39 < C < 3.41$, $C = e^{2\lambda_0}2^c(2/\ln 2)^{4c}$. -/
theorem srC_num : srC_num_stmt := by
  unfold srC_num_stmt srC
  have hl := lam0_num
  have hc := cT_num
  unfold lam0_num_stmt at hl
  unfold cT_num_stmt at hc
  obtain ⟨g1, g2⟩ := hl
  obtain ⟨c1, c2⟩ := hc
  have l2lo := Real.log_two_gt_d9
  have l2hi := Real.log_two_lt_d9
  have l2pos : 0 < Real.log 2 := by linarith
  obtain ⟨a1, a2⟩ := UNUM.log34_bounds
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h34 : Real.log (3 / 4) = Real.log 3 - Real.log 4 := Real.log_div (by norm_num) (by norm_num)
  have h32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  -- interval for log (log 2) (log a = -log (1 - w) - log (3/2), (1 - w)(3a/2) = 1)
  obtain ⟨wa1, wa2⟩ := UNUM2.log_one_sub_bounds_n (794415409 / 20794415409) 3 (by norm_num) (by norm_num)
  obtain ⟨wb1, wb2⟩ := UNUM2.log_one_sub_bounds_n (12412741 / 324912741) 3 (by norm_num) (by norm_num)
  have sa : (0.0389516378 : ℝ) ≤ (∑ i ∈ Finset.range 3, (794415409 / 20794415409 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) := by
    norm_num [Finset.sum_range_succ]
  have ea : (794415409 / 20794415409 : ℝ) ^ (3 + 1) / (1 - 794415409 / 20794415409) ≤ 0.0000022148 := by norm_num
  have sb : (∑ i ∈ Finset.range 3, (12412741 / 324912741 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) ≤ 0.0389516386 := by
    norm_num [Finset.sum_range_succ]
  have eb : (12412741 / 324912741 : ℝ) ^ (3 + 1) / (1 - 12412741 / 324912741) ≤ 0.0000022148 := by norm_num
  have la : Real.log (1 - 794415409 / 20794415409 : ℝ) + (Real.log (3 / 2) + Real.log 0.6931471803) = 0 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have lb : Real.log (1 - 12412741 / 324912741 : ℝ) + (Real.log (3 / 2) + Real.log 0.6931471808) = 0 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have ma : Real.log 0.6931471803 < Real.log (Real.log 2) := Real.log_lt_log (by norm_num) l2lo
  have mb : Real.log (Real.log 2) < Real.log 0.6931471808 := Real.log_lt_log l2pos l2hi
  have hK : Real.log (2 / Real.log 2) = Real.log 2 - Real.log (Real.log 2) :=
    Real.log_div (by norm_num) l2pos.ne'
  have K1 : (1.0596584 : ℝ) ≤ Real.log (2 / Real.log 2) := by rw [hK]; linarith
  have K2 : Real.log (2 / Real.log 2) ≤ 1.0596630 := by rw [hK]; linarith
  -- interval for the product
  have c0 : (0 : ℝ) ≤ cT := by linarith
  have P1 : (0.6931471803 : ℝ) * 0.050044 ≤ Real.log 2 * cT :=
    mul_le_mul l2lo.le (by linarith) (by norm_num) l2pos.le
  have P2 : Real.log 2 * cT ≤ (0.6931471808 : ℝ) * 0.050045 :=
    mul_le_mul l2hi.le (by linarith) c0 (by norm_num)
  have Q1 : (1.0596584 : ℝ) * (4 * 0.050044) ≤ Real.log (2 / Real.log 2) * (4 * cT) :=
    mul_le_mul K1 (by linarith) (by norm_num) (by linarith)
  have Q2 : Real.log (2 / Real.log 2) * (4 * cT) ≤ (1.0596630 : ℝ) * (4 * 0.050045) :=
    mul_le_mul K2 (by linarith) (by linarith) (by norm_num)
  -- to exponential form
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (div_pos (by norm_num) l2pos),
    ← Real.exp_add, ← Real.exp_add]
  set E := 2 * lam0 + Real.log 2 * cT + Real.log (2 / Real.log 2) * (4 * cT) with hE
  have E1 : (1.2228 : ℝ) < E := by rw [hE]; linarith
  have E2 : E < (1.2232 : ℝ) := by rw [hE]; linarith
  -- the four-term estimate of e^x
  have x1 := Real.exp_bound (x := (0.2228 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 4) (by norm_num)
  have x2 := Real.exp_bound (x := (0.2232 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 4) (by norm_num)
  rw [abs_le] at x1 x2
  obtain ⟨x1a, -⟩ := x1
  obtain ⟨-, x2b⟩ := x2
  norm_num [Finset.sum_range_succ, Nat.factorial] at x1a x2b
  have eo1 := Real.exp_one_gt_d9
  have eo2 := Real.exp_one_lt_d9
  have f1 : (1.2493348 : ℝ) ≤ Real.exp 0.2228 := by linarith
  have f2 : Real.exp 0.2232 ≤ (1.2500917 : ℝ) := by linarith
  have u1 : Real.exp (1.2228 : ℝ) = Real.exp 1 * Real.exp 0.2228 := by
    rw [← Real.exp_add]; norm_num
  have u2 : Real.exp (1.2232 : ℝ) = Real.exp 1 * Real.exp 0.2232 := by
    rw [← Real.exp_add]; norm_num
  constructor
  · calc (339 / 100 : ℝ) < 2.7182818283 * 1.2493348 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 0.2228 := mul_le_mul eo1.le f1 (by norm_num) (Real.exp_pos 1).le
      _ = Real.exp 1.2228 := u1.symm
      _ < Real.exp E := Real.exp_lt_exp.2 E1
  · calc Real.exp E < Real.exp 1.2232 := Real.exp_lt_exp.2 E2
      _ = Real.exp 1 * Real.exp 0.2232 := u2
      _ ≤ 2.7182818286 * 1.2500917 := mul_le_mul eo2.le f2 (Real.exp_pos _).le (by norm_num)
      _ < (341 / 100 : ℝ) := by norm_num

end Collatz.Buchi.R3.SRUp
