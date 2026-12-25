/-
Implementation of module `U_BRIDGE` of `R3/Z03`.

* `weak_of_hyp`: from the form of the original, `MaynardThm34Hyp`, to the weak form `MaynardThm34Weak`. For a fixed tuple `L`,
  take the constants of `≪` to be `A₁ := ∑ i, a i + 1`, `A₂ := ∑ i, b i + 1`, and set `x₀' := max x₀ (exp 1)`, `y := x`.
  For `x > exp 1`, `log x > 1`, so `(log x)^{1/ε} ≥ 1` (`a_i ≤ A₁ ≤ A₁ (log x)^{1/ε}`); for `x > 1`, `b_i ≤ A₂ ≤ A₂ x`;
  for `ε < 5/12`, `7/12 + ε ≤ 1`, so `x^{7/12+ε} ≤ x^1 = x`.
* `fixedTwo_of_weak`: `ε = 1/10`. With `x := max x₀ (B + 1) + 3`, the lower bound `c x/(log x)^k > 0` gives
  `clusterCount > 0`, and an element `n ∈ [⌈x⌉₊, ⌊2x⌋₊]` of it satisfies `B < x ≤ ⌈x⌉₊ ≤ n`.
* `fixedTwo_of_hyp`: the composition.

The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.Z03.UBRIDGE`.
-/
import CollatzProof.Buchi.R3.Z03.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z03

open Collatz.Buchi

namespace UBRIDGE

/-- If `x > exp 1`, then `1 < log x`. -/
theorem one_lt_log_of_exp_one_lt {x : ℝ} (hx : Real.exp 1 < x) : 1 < Real.log x := by
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have := Real.log_lt_log h0 hx
  rwa [Real.log_exp] at this

/-- If `x > exp 1`, then `1 < x`. -/
theorem one_lt_of_exp_one_lt {x : ℝ} (hx : Real.exp 1 < x) : 1 < x := by
  have h1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  linarith

/-- If `0 < ε < 5/12` and `1 ≤ x`, then `x^{7/12+ε} ≤ x`. -/
theorem rpow_le_self {x ε : ℝ} (hx : 1 ≤ x) (hε' : ε < 5 / 12) :
    x ^ ((7 : ℝ) / 12 + ε) ≤ x := by
  have hle : (7 : ℝ) / 12 + ε ≤ 1 := by linarith
  calc x ^ ((7 : ℝ) / 12 + ε) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hle
    _ = x := Real.rpow_one x

/-- One term of a finite sum is at most the sum (values in the nonnegative reals). -/
theorem le_sum_cast {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    (f i : ℝ) ≤ ∑ j, (f j : ℝ) :=
  Finset.single_le_sum (f := fun j => (f j : ℝ)) (fun j _ => Nat.cast_nonneg (f j))
    (Finset.mem_univ i)

/-- The sum plus 1 is positive. -/
theorem sum_cast_add_one_pos {k : ℕ} (f : Fin k → ℕ) : 0 < ∑ j, (f j : ℝ) + 1 := by
  have : 0 ≤ ∑ j, (f j : ℝ) := Finset.sum_nonneg (fun j _ => Nat.cast_nonneg (f j))
  linarith

/-- If the count is positive, there is a counted `n` (`n ≥ ⌈x⌉₊`, `m ≤ primeCount a b n`). -/
theorem exists_of_clusterCount_pos {k : ℕ} (m : ℕ) (a b : Fin k → ℕ) (x y : ℝ)
    (h : 0 < clusterCount m a b x y) :
    ∃ n : ℕ, ⌈x⌉₊ ≤ n ∧ m ≤ primeCount a b n := by
  unfold clusterCount at h
  obtain ⟨n, hn⟩ := Finset.card_pos.mp h
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  exact ⟨n, hn.1.1, hn.2⟩

end UBRIDGE

open UBRIDGE

/-! ## The bridge (from the form of the original to the form of the written proof) -/

/-- From the form of the original to the weak form (the constants of `≪` set to `∑ i, a i + 1`, `∑ i, b i + 1`; `y = x`; `ε < 5/12` gives
`x^{7/12+ε} ≤ x`). -/
theorem weak_of_hyp : MaynardThm34Hyp → MaynardThm34Weak := by
  intro h m hm ε hε hε'
  obtain ⟨C₀, hC⟩ := h ε hε
  obtain ⟨k, -, hk⟩ := hC m hm
  refine ⟨k, ?_⟩
  intro a b ha _hb hinj hadm
  obtain ⟨x₀, c, hc, hx⟩ :=
    hk (∑ j, (a j : ℝ) + 1) (∑ j, (b j : ℝ) + 1) (sum_cast_add_one_pos a) (sum_cast_add_one_pos b)
  refine ⟨max x₀ (Real.exp 1), c, hc, ?_⟩
  intro x hx'
  have hx₀ : x₀ < x := lt_of_le_of_lt (le_max_left _ _) hx'
  have hxe : Real.exp 1 < x := lt_of_le_of_lt (le_max_right _ _) hx'
  have hx1 : 1 < x := one_lt_of_exp_one_lt hxe
  have hlog : 1 < Real.log x := one_lt_log_of_exp_one_lt hxe
  have hpow : 1 ≤ Real.log x ^ (1 / ε) :=
    Real.one_le_rpow hlog.le (le_of_lt (one_div_pos.mpr hε))
  refine hx x x hx₀ (rpow_le_self hx1.le hε') le_rfl a b ?_ ?_ hinj hadm
  · intro i
    refine ⟨ha i, ?_⟩
    have hA : 0 < ∑ j, (a j : ℝ) + 1 := sum_cast_add_one_pos a
    calc (a i : ℝ) ≤ ∑ j, (a j : ℝ) := le_sum_cast a i
      _ ≤ ∑ j, (a j : ℝ) + 1 := by linarith
      _ = (∑ j, (a j : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ (∑ j, (a j : ℝ) + 1) * Real.log x ^ (1 / ε) :=
          mul_le_mul_of_nonneg_left hpow hA.le
  · intro i
    have hB : 0 < ∑ j, (b j : ℝ) + 1 := sum_cast_add_one_pos b
    calc (b i : ℝ) ≤ ∑ j, (b j : ℝ) := le_sum_cast b i
      _ ≤ ∑ j, (b j : ℝ) + 1 := by linarith
      _ = (∑ j, (b j : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ (∑ j, (b j : ℝ) + 1) * x := mul_le_mul_of_nonneg_left hx1.le hB.le

/-- From the weak form to the form used in the written proof (`ε = 1/10`; take one `n` from the lower bound `c x/(log x)^k > 0`). -/
theorem fixedTwo_of_weak (m : ℕ) (hm : 1 ≤ m) : MaynardThm34Weak → MaynardFixedTwo m := by
  intro hw
  obtain ⟨k, hk⟩ := hw m hm (1 / 10) (by norm_num) (by norm_num)
  refine ⟨k, ?_⟩
  intro a b ha hb hinj hadm B
  obtain ⟨x₀, c, hc, hx⟩ := hk a b ha hb hinj hadm
  set x : ℝ := max x₀ ((B : ℝ) + 1) + 3 with hxdef
  have hx₀ : x₀ < x := by
    have := le_max_left x₀ ((B : ℝ) + 1)
    linarith
  have hxB : (B : ℝ) + 1 < x := by
    have := le_max_right x₀ ((B : ℝ) + 1)
    linarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hx1 : 1 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hpos : 0 < c * x / Real.log x ^ k :=
    div_pos (mul_pos hc (by linarith)) (pow_pos hlog k)
  have hcnt : (0 : ℝ) < (clusterCount m a b x x : ℝ) := lt_of_lt_of_le hpos (hx x hx₀)
  obtain ⟨n, hn, hpc⟩ := exists_of_clusterCount_pos m a b x x (Nat.cast_pos.mp hcnt)
  refine ⟨n, ?_, hpc⟩
  have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have h2 : (⌈x⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have : (B : ℝ) < (n : ℝ) := by linarith
  exact_mod_cast this

/-- The composition. -/
theorem fixedTwo_of_hyp (m : ℕ) (hm : 1 ≤ m) (h : MaynardThm34Hyp) : MaynardFixedTwo m :=
  fixedTwo_of_weak m hm (weak_of_hyp h)

end Collatz.Buchi.R3.Z03
