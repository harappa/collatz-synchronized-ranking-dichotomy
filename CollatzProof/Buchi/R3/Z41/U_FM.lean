/-
Implementation of the module `U_FM` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).
Declarations: `log_line`, `firstMoment_le_gf`, `firstMoment_cell`.

Route:
* Term by term, $(1-x)^e \le \exp(e(\beta - 1 - \ln\beta - \beta x))$ (`log_line`; when $1 - x = 0$, the left side is 0 or $e = 0$).
* With $e = N - 2k$, $x = \lvert U'\rvert/N$: $e\beta x = \beta(1 - k/n)\lvert U'\rvert$, and $\exp(-\beta(1 - k/n))^{\lvert U'\rvert} \le w^{\lvert U'\rvert}$.
* $\sum_{\lvert K\rvert = k}w^{\lvert U'\rvert} \le z^{-k}\sum_K z^{\lvert K\rvert}w^{\lvert U'\rvert} = z^{-k}(1 + w^2Z_d) \le z^{-k}(1 + wZ_d)$.
* Cells: divide the exponent by $n$, and use monotonicity in $k/n \in [a, b]$ and $\ln(1 + wZ_d)/2^d \le \ln(1 + wZ_D)/2^D$ (induction with `zit_step_le`).
-/
import CollatzProof.Buchi.R3.Z41.Statements
import CollatzProof.Buchi.R3.Z41.U_GF

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

/-- The tangent line: $\ln(1 - x) \le \beta - 1 - \ln\beta - \beta x$ ($\beta > 0$, $x < 1$). -/
theorem log_line (β x : ℝ) (hβ : 0 < β) (hx : x < 1) :
    Real.log (1 - x) ≤ β - 1 - Real.log β - β * x := by
  have hy : 0 < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos (mul_pos hβ hy)
  rw [Real.log_mul hβ.ne' hy.ne'] at h
  have e : β * (1 - x) = β - β * x := by ring
  linarith

namespace UFM

/-- One term: if $0 \le 1 - x$, then $(1-x)^e \le \exp(e(\beta - 1 - \ln\beta - \beta x))$. -/
theorem pow_le_exp_line (β x : ℝ) (hβ : 0 < β) (hx0 : 0 ≤ 1 - x) (e : ℕ) :
    (1 - x) ^ e ≤ Real.exp ((e : ℝ) * (β - 1 - Real.log β - β * x)) := by
  rcases hx0.lt_or_eq with hpos | hzero
  · rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_left (log_line β x hβ (by linarith)) (Nat.cast_nonneg e)
  · rw [← hzero]
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      simp
    · rw [zero_pow he.ne']
      exact (Real.exp_pos _).le

/-- An upper bound for one term: $(1 - u/N)^{N-2k} \le e^{(N-2k)(\beta - 1 - \ln\beta)}w^u$ ($u \le N$, $e^{-\beta(1-k/n)} \le w$). -/
theorem term_le (d k u : ℕ) (hk : 2 * k ≤ 2 ^ (d + 1)) (hu : u ≤ 2 ^ (d + 1)) (β w : ℝ) (hβ : 0 < β)
    (hw : Real.exp (-(β * (1 - (k : ℝ) / (2 : ℝ) ^ d))) ≤ w) :
    (1 - (u : ℝ) / (2 : ℝ) ^ (d + 1)) ^ (2 ^ (d + 1) - 2 * k) ≤
      Real.exp (((2 : ℝ) ^ (d + 1) - 2 * k) * (β - 1 - Real.log β)) * w ^ u := by
  have hN : (0 : ℝ) < 2 ^ (d + 1) := by positivity
  have hn : (0 : ℝ) < 2 ^ d := by positivity
  have hx0 : 0 ≤ 1 - (u : ℝ) / 2 ^ (d + 1) := by
    have : (u : ℝ) ≤ 2 ^ (d + 1) := by exact_mod_cast hu
    rw [sub_nonneg, div_le_one hN]
    exact this
  have he : ((2 ^ (d + 1) - 2 * k : ℕ) : ℝ) = (2 : ℝ) ^ (d + 1) - 2 * k := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  refine (pow_le_exp_line β _ hβ hx0 _).trans ?_
  rw [he]
  have hsplit : ((2 : ℝ) ^ (d + 1) - 2 * k) * (β - 1 - Real.log β - β * ((u : ℝ) / 2 ^ (d + 1))) =
      ((2 : ℝ) ^ (d + 1) - 2 * k) * (β - 1 - Real.log β) +
        (u : ℝ) * (-(β * (1 - (k : ℝ) / 2 ^ d))) := by
    have h2 : (2 : ℝ) ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    rw [h2]
    field_simp
    ring
  rw [hsplit, Real.exp_add, Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact pow_le_pow_left₀ (Real.exp_pos _).le hw u

/-- $\ln(1 + wZ_{D+j}) \le 2^j\ln(1 + wZ_D)$ (induction with `zit_step_le`). -/
theorem log_gf_step (w z : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : 0 ≤ z) (D : ℕ) :
    ∀ j : ℕ, Real.log (1 + w * Zit w z (D + j)) ≤ (2 : ℝ) ^ j * Real.log (1 + w * Zit w z D) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < 1 + w * Zit w z (D + j) := by
      have := zit_nonneg w z hw0 hz (D + j)
      have : 0 ≤ w * Zit w z (D + j) := mul_nonneg hw0 this
      linarith
    have hpos' : 0 < 1 + w * Zit w z (D + j + 1) := by
      have := zit_nonneg w z hw0 hz (D + j + 1)
      have : 0 ≤ w * Zit w z (D + j + 1) := mul_nonneg hw0 this
      linarith
    have h1 : Real.log (1 + w * Zit w z (D + j + 1)) ≤ Real.log ((1 + w * Zit w z (D + j)) ^ 2) :=
      Real.log_le_log hpos' (zit_step_le w z hw0 hw1 hz (D + j))
    rw [Real.log_pow] at h1
    have e : D + (j + 1) = D + j + 1 := by omega
    rw [e, pow_succ]
    push_cast at h1
    nlinarith

/-- For $d \ge D$, $\ln(1 + wZ_d) \le 2^d\cdot\ln(1 + wZ_D)/2^D$. -/
theorem log_gf_le (w z : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : 0 ≤ z) (D d : ℕ) (hDd : D ≤ d) :
    Real.log (1 + w * Zit w z d) ≤ (2 : ℝ) ^ d * (Real.log (1 + w * Zit w z D) / (2 : ℝ) ^ D) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hDd
  have h := log_gf_step w z hw0 hw1 hz D j
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  have e : (2 : ℝ) ^ (D + j) * (Real.log (1 + w * Zit w z D) / (2 : ℝ) ^ D) =
      (2 : ℝ) ^ j * Real.log (1 + w * Zit w z D) := by
    rw [pow_add]
    field_simp
  rw [e]
  exact h

end UFM

/-- **An upper bound for the first moment**: if $z \ge 1$, $\beta \ge 1$, $0 < w \le 1$ and $e^{-\beta(1 - k/n)} \le w$, then
$P_d(k) \le e^{(N-2k)(\beta - 1 - \ln\beta)} z^{-k}(1 + wZ_d)$. -/
theorem firstMoment_le_gf (d k : ℕ) (hk : 2 * k ≤ 2 ^ (d + 1)) (z β w : ℝ) (hz : 1 ≤ z) (hβ : 1 ≤ β)
    (hw0 : 0 < w) (hw1 : w ≤ 1) (hw : Real.exp (-(β * (1 - (k : ℝ) / (2 : ℝ) ^ d))) ≤ w) :
    firstMoment d k ≤ Real.exp (((2 : ℝ) ^ (d + 1) - 2 * k) * (β - 1 - Real.log β)) * (1 / z) ^ k *
      (1 + w * Zit w z d) := by
  have hz0 : 0 < z := by linarith
  have hE0 : 0 ≤ Real.exp (((2 : ℝ) ^ (d + 1) - 2 * k) * (β - 1 - Real.log β)) := (Real.exp_pos _).le
  have hzk0 : 0 ≤ (1 / z) ^ k := by positivity
  have hcard : ∀ K : Finset (Fin (2 ^ (d + 1))), (clos d K).card ≤ 2 ^ (d + 1) := fun K =>
    (Finset.card_le_univ _).trans (by simp)
  have hzk : (1 / z) ^ k * z ^ k = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hz0.ne', one_pow]
  unfold firstMoment
  calc ∑ K ∈ (oddH d).powersetCard k,
        (1 - ((clos d K).card : ℝ) / (2 : ℝ) ^ (d + 1)) ^ (2 ^ (d + 1) - 2 * k)
      ≤ ∑ K ∈ (oddH d).powersetCard k,
          Real.exp (((2 : ℝ) ^ (d + 1) - 2 * k) * (β - 1 - Real.log β)) * w ^ (clos d K).card := by
        apply Finset.sum_le_sum
        intro K _
        exact UFM.term_le d k _ hk (hcard K) β w (by linarith) hw
    _ = Real.exp (((2 : ℝ) ^ (d + 1) - 2 * k) * (β - 1 - Real.log β)) *
          ((1 / z) ^ k * ∑ K ∈ (oddH d).powersetCard k, z ^ K.card * w ^ (clos d K).card) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun K hK => ?_
        rw [(Finset.mem_powersetCard.1 hK).2, ← mul_assoc ((1 / z) ^ k), hzk, one_mul]
    _ ≤ Real.exp (((2 : ℝ) ^ (d + 1) - 2 * k) * (β - 1 - Real.log β)) *
          ((1 / z) ^ k * ∑ K ∈ (oddH d).powerset, z ^ K.card * w ^ (clos d K).card) := by
        apply mul_le_mul_of_nonneg_left _ hE0
        apply mul_le_mul_of_nonneg_left _ hzk0
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro K hK
          exact Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hK).1
        · intro K _ _
          positivity
    _ = Real.exp (((2 : ℝ) ^ (d + 1) - 2 * k) * (β - 1 - Real.log β)) *
          ((1 / z) ^ k * (1 + w ^ 2 * Zit w z d)) := by
        rw [gf_identity]
    _ ≤ Real.exp (((2 : ℝ) ^ (d + 1) - 2 * k) * (β - 1 - Real.log β)) * (1 / z) ^ k *
          (1 + w * Zit w z d) := by
        have hZ := zit_nonneg w z hw0.le hz0.le d
        have hww : w ^ 2 ≤ w := by nlinarith
        have h : w ^ 2 * Zit w z d ≤ w * Zit w z d := mul_le_mul_of_nonneg_right hww hZ
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hE0 hzk0)

/-- **The lemma for a cell**: from the numerical conditions of a cell $[a, b]$, $P_d(k) \le e^{\mathrm{target}\cdot n}$ for $d \ge D$, $k/n \in [a, b]$. -/
theorem firstMoment_cell (a b z β w target : ℝ) (D : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hz : 1 ≤ z) (hβ : 1 ≤ β) (hw0 : 0 < w) (hw1 : w ≤ 1) (hw : Real.exp (-(β * (1 - b))) ≤ w)
    (hnum : 2 * (1 - a) * (β - 1 - Real.log β) - a * Real.log z +
      Real.log (1 + w * Zit w z D) / (2 : ℝ) ^ D ≤ target) :
    ∀ d k : ℕ, D ≤ d → a * (2 : ℝ) ^ d ≤ k → (k : ℝ) ≤ b * (2 : ℝ) ^ d →
      firstMoment d k ≤ Real.exp (target * (2 : ℝ) ^ d) := by
  intro d k hDd hak hkb
  have hn : (0 : ℝ) < 2 ^ d := by positivity
  have hz0 : 0 < z := by linarith
  have hkn : (k : ℝ) ≤ 2 ^ d := hkb.trans (by nlinarith)
  have hk : 2 * k ≤ 2 ^ (d + 1) := by
    have h1 : (k : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by push_cast; exact hkn
    have h2 : k ≤ 2 ^ d := by exact_mod_cast h1
    rw [pow_succ]
    omega
  have hw' : Real.exp (-(β * (1 - (k : ℝ) / (2 : ℝ) ^ d))) ≤ w := by
    refine le_trans (Real.exp_le_exp.2 ?_) hw
    have : (k : ℝ) / 2 ^ d ≤ b := by rw [div_le_iff₀ hn]; exact hkb
    nlinarith
  refine (firstMoment_le_gf d k hk z β w hz hβ hw0 hw1 hw').trans ?_
  have hc : 0 ≤ β - 1 - Real.log β := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < β)
    linarith
  have hlz : 0 ≤ Real.log z := Real.log_nonneg hz
  have hZd := zit_nonneg w z hw0.le hz0.le d
  have hpos : 0 < 1 + w * Zit w z d := by
    have : 0 ≤ w * Zit w z d := mul_nonneg hw0.le hZd
    linarith
  have hlog := UFM.log_gf_le w z hw0.le hw1 hz0.le D d hDd
  have h1z : (1 / z) ^ k = Real.exp ((k : ℝ) * (-Real.log z)) := by
    rw [Real.exp_nat_mul, ← Real.log_inv, Real.exp_log (by positivity), one_div]
  rw [h1z, ← Real.exp_log hpos, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hA : ((2 : ℝ) ^ (d + 1) - 2 * k) * (β - 1 - Real.log β) ≤
      (2 * (1 - a) * (β - 1 - Real.log β)) * (2 : ℝ) ^ d := by
    have h2 : (2 : ℝ) ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    have : (2 : ℝ) ^ (d + 1) - 2 * k ≤ 2 * (1 - a) * (2 : ℝ) ^ d := by rw [h2]; linarith
    nlinarith
  have hB : a * (2 : ℝ) ^ d * Real.log z ≤ (k : ℝ) * Real.log z :=
    mul_le_mul_of_nonneg_right hak hlz
  have hC : (2 : ℝ) ^ d * (2 * (1 - a) * (β - 1 - Real.log β) - a * Real.log z +
      Real.log (1 + w * Zit w z D) / (2 : ℝ) ^ D) ≤ (2 : ℝ) ^ d * target :=
    mul_le_mul_of_nonneg_left hnum hn.le
  nlinarith

end Collatz.Buchi.R3.Z41
