/-
Implementation module `U_LLOG` (the $x$ form of corollary `F3.q1wait`: a waiting of $\lfloor c'\ln\ln x\rfloor$ steps cannot be guaranteed).
The $x$ form of corollary `F8a.topwait` also uses `loglog_of_log` from here.
-/
import CollatzProof.Buchi.R3.F3.U_WAIT
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace Collatz.Buchi.R3.F3

open Collatz.Buchi Collatz.Buchi.R3.F22a

universe u

theorem ell_le_self {k : ℕ} (hk : 2 ≤ k) (x : ℕ) : ell k x ≤ x := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp [ell]
  · have h1 : k ^ ell k x ≤ k * x := Nat.base_pow_length_digits_le k x (by omega) (by omega)
    cases hl : ell k x with
    | zero => omega
    | succ m =>
      rw [hl, pow_succ] at h1
      have h4 : k ^ m ≤ x :=
        Nat.le_of_mul_le_mul_right (a := k ^ m) (b := x) (c := k) (by rw [mul_comm x k]; exact h1) (by omega)
      have h2 : 2 ^ m ≤ k ^ m := Nat.pow_le_pow_left hk _
      have h3 : m < 2 ^ m := Nat.lt_two_pow_self
      omega

/-- From the width form ($c\ln n$) to the point form ($c'\ln\ln x$): if $c' < 1/\ln M$, use the width form with some $c$ such that $c' < c < 1/\ln M$. -/
theorem loglog_of_log {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop} {B : ℕ} {M : ℝ}
    (hlog : ∀ c : ℝ, c < 1 / Real.log M → ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∃ x r : ℕ, ell k x ≤ n ∧
      n < 2 * ell k x ∧ c * Real.log n ≤ r ∧ Fails R B x r)
    (c' : ℝ) (hc' : c' < 1 / Real.log M) (X : ℕ) :
    ∃ x r : ℕ, X ≤ x ∧ c' * Real.log (Real.log x) ≤ r ∧ Fails R B x r := by
  set c : ℝ := (c' + 1 / Real.log M) / 2 with hcdef
  have hc1 : c' < c := by rw [hcdef]; linarith
  have hc2 : c < 1 / Real.log M := by rw [hcdef]; linarith
  obtain ⟨n1, hn1⟩ := hlog c hc2
  obtain ⟨n2, hn2⟩ := exists_nat_ge (Real.exp (c' * Real.log (Real.log k) / (c - c')))
  obtain ⟨x, r, hle, hlt, hr, hF⟩ := hn1 (max n1 (max (2 * X + 6) n2)) (le_max_left _ _)
  have hXn : 2 * X + 6 ≤ max n1 (max (2 * X + 6) n2) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn2n : n2 ≤ max n1 (max (2 * X + 6) n2) := le_trans (le_max_right _ _) (le_max_right _ _)
  set n := max n1 (max (2 * X + 6) n2) with hndef
  have hxl := ell_le_self hk x
  have hx3 : 3 ≤ x := by omega
  refine ⟨x, r, by omega, ?_, hF⟩
  have hxR : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hlogx : 1 < Real.log x := by
    have : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
  have hll : 0 < Real.log (Real.log x) := Real.log_pos hlogx
  have hr0 : (0 : ℝ) ≤ r := by positivity
  rcases le_or_gt c' 0 with h0 | h0
  · have : c' * Real.log (Real.log x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hll.le
    linarith
  · have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have hlk : 0 < Real.log k := Real.log_pos hkR
    have hxk : (x : ℝ) ≤ (k : ℝ) ^ n := by
      have h1 : x < k ^ ell k x := Nat.lt_base_pow_length_digits (by omega)
      have h2 : k ^ ell k x ≤ k ^ n := Nat.pow_le_pow_right (by omega) hle
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h1 h2))
    have hnpos : (0 : ℝ) < n := by
      have : (0 : ℕ) < n := by omega
      exact_mod_cast this
    have hlx : Real.log x ≤ n * Real.log k := by
      rw [← Real.log_pow]; exact Real.log_le_log (by linarith) hxk
    have hllx : Real.log (Real.log x) ≤ Real.log n + Real.log (Real.log k) := by
      rw [← Real.log_mul (ne_of_gt hnpos) (ne_of_gt hlk)]
      exact Real.log_le_log (by linarith) hlx
    have hcc : 0 < c - c' := by linarith
    have hlogn : c' * Real.log (Real.log k) / (c - c') ≤ Real.log n := by
      have hn2R : (n2 : ℝ) ≤ n := by exact_mod_cast hn2n
      rw [← Real.log_exp (c' * Real.log (Real.log k) / (c - c'))]
      exact Real.log_le_log (Real.exp_pos _) (le_trans hn2 hn2R)
    rw [div_le_iff₀ hcc] at hlogn
    have h4 : c' * Real.log (Real.log x) ≤ c' * (Real.log n + Real.log (Real.log k)) :=
      mul_le_mul_of_nonneg_left hllx h0.le
    linarith

/-- **The $x$ form of corollary `F3.q1wait`**. -/
theorem q1waitLogLog : q1waitLogLog_stmt.{u} := by
  intro σ _ k hk R A hA ht hw c hc B X
  exact loglog_of_log hk (fun c hc => q1waitLog hk hA ht hw c hc B) c hc X

end Collatz.Buchi.R3.F3
