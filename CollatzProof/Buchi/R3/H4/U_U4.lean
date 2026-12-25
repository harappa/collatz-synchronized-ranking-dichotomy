import CollatzProof.Buchi.R3.H4.Defs
import CollatzProof.Buchi.R3.F12.F0D

/-!
# Module `U_U4` of `R3/H4`: steering the slope (an integer form of the irrationality of $\log_k(3/2)$)


Route: $\alpha := \log_k 3 - \log_k 2 = -\log_k(2/3)$ is irrational (`F12.irr_logb_two_thirds`).
By `F12.rot` (from Dirichlet's approximation, an irrational rotation visits an open interval at large
$t$), take $J \ge J_0$ with $\{c + J\alpha\} \in (0, \min(\delta, 1))$ ($c := \log_k u - \log_k w - \log_k A$,
$\delta := \log_k(B/A)$), and set $E := \lfloor c + J\alpha\rfloor$. Taking $J$ large gives $c + J\alpha \ge 0$
($E \ge 0$). Real numbers are used only internally; the conclusion is an integer inequality.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

namespace UU4

/-- $\log_k 3 - \log_k 2$ is irrational. -/
lemma irr_alpha {k : ℕ} (hk : 2 ≤ k) : Irrational (Real.logb k 3 - Real.logb k 2) := by
  have h := (Collatz.Buchi.R3.F12.irr_logb_two_thirds hk).neg
  have e : -Real.logb k (2 / 3) = Real.logb k 3 - Real.logb k 2 := by
    rw [Real.logb_div (by norm_num) (by norm_num)]; ring
  rwa [e] at h

/-- $\log_k 3 - \log_k 2 > 0$. -/
lemma alpha_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Real.logb k 3 - Real.logb k 2 := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have := Real.logb_lt_logb hk1 (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
  linarith

/-- The logarithm of a product. -/
lemma logb_lhs {k : ℕ} (hk : 2 ≤ k) (A w : ℝ) (hA : 0 < A) (hw : 0 < w) (E J : ℕ) :
    Real.logb k (A * (k : ℝ) ^ E * w * 2 ^ J) =
      Real.logb k A + E + Real.logb k w + J * Real.logb k 2 := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one hk1]
  ring

lemma logb_rhs {k : ℕ} (u : ℝ) (hu : 0 < u) (J : ℕ) :
    Real.logb k (u * 3 ^ J) = Real.logb k u + J * Real.logb k 3 := by
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]

end UU4

open UU4 in
/-- There is `J ≥ J0` such that `u 3^J / (w 2^J)` lies in the multiplicative window `(A k^E, B k^E)` (`1 ≤ A < B`). -/
theorem slope_steer {k : ℕ} (hk : 2 ≤ k) (u w A B : ℕ) (hu : 1 ≤ u) (hw : 1 ≤ w) (hA : 1 ≤ A)
    (hAB : A < B) (J0 : ℕ) :
    ∃ J E, J0 ≤ J ∧ A * k ^ E * w * 2 ^ J < u * 3 ^ J ∧ u * 3 ^ J < B * k ^ E * w * 2 ^ J := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hBR : (0 : ℝ) < B := by exact_mod_cast (lt_of_lt_of_le hA hAB.le)
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  set α := Real.logb k 3 - Real.logb k 2 with hα
  have hαpos : 0 < α := alpha_pos hk
  set c := Real.logb k u - Real.logb k w - Real.logb k A with hc
  set δ := Real.logb k B - Real.logb k A with hδ
  have hδpos : 0 < δ := by
    have : Real.logb k A < Real.logb k B :=
      Real.logb_lt_logb hk1 hAR (by exact_mod_cast hAB)
    linarith
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℕ, -c / α < T1 := exists_nat_gt _
  obtain ⟨t, ht, hfr⟩ := Collatz.Buchi.R3.F12.rot (irr_alpha hk) c 0 (min δ 1) le_rfl
    (lt_min hδpos one_pos) (min_le_right _ _) (max J0 T1)
  have hx0 : 0 ≤ c + t * α := by
    have h1 : (T1 : ℝ) ≤ t := by exact_mod_cast le_trans (le_max_right _ _) ht
    have h2 : -c < T1 * α := by rwa [div_lt_iff₀ hαpos] at hT1
    nlinarith
  set x := c + t * α with hx
  refine ⟨t, ⌊x⌋₊, le_trans (le_max_left _ _) ht, ?_, ?_⟩
  · have hfl : (⌊x⌋₊ : ℝ) = ((⌊x⌋ : ℤ) : ℝ) := natCast_floor_eq_intCast_floor hx0
    have hf1 : (⌊x⌋₊ : ℝ) < x := by
      have := hfr.1
      rw [Int.fract] at this
      rw [hfl]; linarith
    have hR : (A : ℝ) * (k : ℝ) ^ ⌊x⌋₊ * w * 2 ^ t < u * 3 ^ t := by
      rw [← Real.logb_lt_logb_iff hk1 (by positivity) (by positivity), logb_lhs hk _ _ hAR hwR,
        logb_rhs _ huR]
      rw [hx, hc, hα] at hf1
      linarith
    exact_mod_cast hR
  · have hfl : (⌊x⌋₊ : ℝ) = ((⌊x⌋ : ℤ) : ℝ) := natCast_floor_eq_intCast_floor hx0
    have hf2 : x < (⌊x⌋₊ : ℝ) + δ := by
      have := hfr.2
      rw [Int.fract] at this
      have hm : min δ 1 ≤ δ := min_le_left _ _
      rw [hfl]; linarith
    have hR : (u : ℝ) * 3 ^ t < B * (k : ℝ) ^ ⌊x⌋₊ * w * 2 ^ t := by
      rw [← Real.logb_lt_logb_iff hk1 (by positivity) (by positivity), logb_lhs hk _ _ hBR hwR,
        logb_rhs _ huR]
      rw [hx, hc, hα, hδ] at hf2
      linarith
    exact_mod_cast hR

end Collatz.Buchi.R3.H4
