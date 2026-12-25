/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_A1b`.
The form after the change of statement: the conclusions of `dense_lin` and `rat_hit` are `(1 ≤ y ∧ 1 ≤ x)` (separating words with both components positive).

Route (Dirichlet's `Real.exists_int_int_abs_mul_sub_le` is not in the import closure of this module, so
Mathlib's `AddSubgroup.dense_or_cyclic` is used instead):
* `dense_lin`: $\{j + k\theta \mid j, k \in \mathbb Z\}$ is not cyclic ($\theta$ irrational), hence dense. From it take
  $0 < \lvert\delta\rvert < \min(b - a, 1)$, $\delta = j - k\theta$, $k \ge 1$, $j \ge 0$, and
  walk in steps of $\delta$ from a starting point (value $\le a$ if $\delta > 0$, value $\ge b$ if $\delta < 0$, both components $\ge 1$) into the interval.
* `rat_hit`: from Bézout's $Pu + Qv = 1$, $Q(vz) - P(-uz) = z$; shift the solution by multiples of $(P, Q)$ to make both components positive.
-/
import CollatzProof.Buchi.R3.LexMax.Defs
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

namespace UA1b

/-- A walk: if $0 < \delta < b - a$ and $v_0 \le a$, then $a < v_0 + t\delta < b$ for some $t \in \mathbb N$. -/
theorem walk (a b v0 δ : ℝ) (hδ : 0 < δ) (hδb : δ < b - a) (hv : v0 ≤ a) :
    ∃ t : ℕ, a < v0 + (t : ℝ) * δ ∧ v0 + (t : ℝ) * δ < b := by
  have hq : 0 ≤ (a - v0) / δ := div_nonneg (by linarith) hδ.le
  refine ⟨⌊(a - v0) / δ⌋₊ + 1, ?_, ?_⟩
  · have h1 : (a - v0) / δ < (⌊(a - v0) / δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hδ] at h1
    push_cast
    linarith
  · have h2 : (⌊(a - v0) / δ⌋₊ : ℝ) ≤ (a - v0) / δ := Nat.floor_le hq
    rw [le_div_iff₀ hδ] at h2
    push_cast
    nlinarith

/-- $\{j + k\theta\}$ is dense ($\theta$ irrational). -/
theorem closure_dense (θ : ℝ) (hirr : Irrational θ) :
    Dense (AddSubgroup.closure ({1, θ} : Set ℝ) : Set ℝ) := by
  rcases AddSubgroup.dense_or_cyclic (AddSubgroup.closure ({1, θ} : Set ℝ)) with h | ⟨c, hc⟩
  · exact h
  · exfalso
    have h1 : (1 : ℝ) ∈ AddSubgroup.closure ({c} : Set ℝ) := by
      rw [← hc]; exact AddSubgroup.subset_closure (by simp)
    have h2 : θ ∈ AddSubgroup.closure ({c} : Set ℝ) := by
      rw [← hc]; exact AddSubgroup.subset_closure (by simp)
    rw [AddSubgroup.mem_closure_singleton] at h1 h2
    obtain ⟨p, hp⟩ := h1
    obtain ⟨q, hq⟩ := h2
    rw [zsmul_eq_mul] at hp hq
    have hp0 : (p : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hp; exact zero_ne_one hp
    have hθ : θ = ((q / p : ℚ) : ℝ) := by
      push_cast
      rw [← hq, eq_div_iff hp0]
      calc (q : ℝ) * c * p = q * (p * c) := by ring
        _ = q := by rw [hp, mul_one]
    exact hirr.ne_rat _ hθ

/-- A small difference: if $0 < \varepsilon \le 1$, there are $k \ge 1$, $j \ge 0$ with $0 \ne j - k\theta$ and $\lvert j - k\theta\rvert < \varepsilon$. -/
theorem small_elt (θ : ℝ) (hθ : 0 < θ) (hirr : Irrational θ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ j k : ℕ, 1 ≤ k ∧ (j : ℝ) - (k : ℝ) * θ ≠ 0 ∧ |(j : ℝ) - (k : ℝ) * θ| < ε := by
  obtain ⟨g, hgS, hg0, hgε⟩ := (closure_dense θ hirr).exists_between hε
  rw [SetLike.mem_coe, AddSubgroup.mem_closure_pair] at hgS
  obtain ⟨m, n, hmn⟩ := hgS
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at hmn
  -- Build a pair of integers (j, k) (k > 0) and δ = j - kθ (δ = ±g)
  have key : ∃ j k : ℤ, 0 < k ∧ (j : ℝ) - (k : ℝ) * θ ≠ 0 ∧ |(j : ℝ) - (k : ℝ) * θ| < ε := by
    rcases lt_trichotomy n 0 with hn | hn | hn
    · refine ⟨m, -n, by omega, ?_, ?_⟩
      · push_cast; intro h; linarith
      · push_cast
        rw [abs_lt]; constructor <;> linarith
    · exfalso
      rw [hn, Int.cast_zero, zero_mul, add_zero] at hmn
      have h1 : (0 : ℤ) < m := by exact_mod_cast (hmn ▸ hg0)
      have h2 : m < 1 := by
        have : (m : ℝ) < 1 := by rw [hmn]; linarith
        exact_mod_cast this
      omega
    · refine ⟨-m, n, hn, ?_, ?_⟩
      · push_cast; intro h; linarith
      · push_cast
        rw [abs_lt]; constructor <;> linarith
  obtain ⟨j, k, hk, hne, habs⟩ := key
  have hkθ : 0 < (k : ℝ) * θ := mul_pos (by exact_mod_cast hk) hθ
  have hj : 0 ≤ j := by
    have hlt : (-1 : ℝ) < j := by
      rw [abs_lt] at habs
      linarith [habs.1]
    have : (-1 : ℤ) < j := by exact_mod_cast hlt
    omega
  refine ⟨j.toNat, k.toNat, by omega, ?_, ?_⟩
  · have e1 : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hj]
    have e2 : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hk.le]
    rw [e1, e2]; exact hne
  · have e1 : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hj]
    have e2 : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hk.le]
    rw [e1, e2]; exact habs

end UA1b

open UA1b in
/-- A part of `U_A1b`: for an irrational ratio, $\{y - \theta x\}$ is dense (with $y, x \ge 1$). -/
theorem dense_lin (θ : ℝ) (hθ : 0 < θ) (hirr : Irrational θ) (a b : ℝ) (hab : a < b) :
    ∃ y x : ℕ, (1 ≤ y ∧ 1 ≤ x) ∧ a < (y : ℝ) - θ * x ∧ (y : ℝ) - θ * x < b := by
  set ε := min (b - a) 1 with hε
  have hε0 : 0 < ε := lt_min (by linarith) one_pos
  have hεba : ε ≤ b - a := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  obtain ⟨j, k, hk, hne, habs⟩ := small_elt θ hθ hirr ε hε0 hε1
  set δ := (j : ℝ) - (k : ℝ) * θ with hδ
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- δ < 0: walk downward from a starting point (x = 1) with value ≥ b
    obtain ⟨n0, hn0⟩ := exists_nat_gt (b + θ)
    have hv : -((n0 + 1 : ℕ) - θ * ((1 : ℕ) : ℝ)) ≤ -b := by push_cast; linarith
    have hδ' : 0 < -δ := by linarith
    have hδb : -δ < -a - -b := by
      have : -δ < ε := by rw [abs_lt] at habs; linarith [habs.1]
      linarith
    obtain ⟨t, ht1, ht2⟩ := walk (-b) (-a) _ (-δ) hδ' hδb hv
    refine ⟨n0 + 1 + t * j, 1 + t * k, ⟨by omega, by omega⟩, ?_, ?_⟩
    · have : ((n0 + 1 + t * j : ℕ) : ℝ) - θ * ((1 + t * k : ℕ) : ℝ) =
          ((n0 + 1 : ℕ) - θ * ((1 : ℕ) : ℝ)) + (t : ℝ) * δ := by
        rw [hδ]; push_cast; ring
      rw [this]; linarith
    · have : ((n0 + 1 + t * j : ℕ) : ℝ) - θ * ((1 + t * k : ℕ) : ℝ) =
          ((n0 + 1 : ℕ) - θ * ((1 : ℕ) : ℝ)) + (t : ℝ) * δ := by
        rw [hδ]; push_cast; ring
      rw [this]; linarith
  · -- δ > 0: walk upward from a starting point (y = 1) with value ≤ a
    obtain ⟨n0, hn0⟩ := exists_nat_gt ((1 - a) / θ)
    have hθn : 1 - a < θ * (n0 : ℝ) := by
      rw [div_lt_iff₀ hθ] at hn0; linarith
    have hv : ((1 : ℕ) : ℝ) - θ * ((n0 + 1 : ℕ) : ℝ) ≤ a := by push_cast; nlinarith
    have hδb : δ < b - a := by
      have : δ < ε := by rw [abs_lt] at habs; linarith [habs.2]
      linarith
    obtain ⟨t, ht1, ht2⟩ := walk a b _ δ hpos hδb hv
    refine ⟨1 + t * j, n0 + 1 + t * k, ⟨by omega, by omega⟩, ?_, ?_⟩
    · have : ((1 + t * j : ℕ) : ℝ) - θ * ((n0 + 1 + t * k : ℕ) : ℝ) =
          (((1 : ℕ) : ℝ) - θ * ((n0 + 1 : ℕ) : ℝ)) + (t : ℝ) * δ := by
        rw [hδ]; push_cast; ring
      rw [this]; exact ht1
    · have : ((1 + t * j : ℕ) : ℝ) - θ * ((n0 + 1 + t * k : ℕ) : ℝ) =
          (((1 : ℕ) : ℝ) - θ * ((n0 + 1 : ℕ) : ℝ)) + (t : ℝ) * δ := by
        rw [hδ]; push_cast; ring
      rw [this]; exact ht2

/-- A part of `U_A1b`: for a reduced fraction `P/Q`, $Qy - Px$ takes every integer value (with $y, x \ge 1$). -/
theorem rat_hit (P Q : ℕ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hcop : Nat.Coprime P Q) (z : ℤ) :
    ∃ y x : ℕ, (1 ≤ y ∧ 1 ≤ x) ∧ (Q : ℤ) * y - (P : ℤ) * x = z := by
  have hb : ((Nat.gcd P Q : ℕ) : ℤ) = (P : ℤ) * Nat.gcdA P Q + (Q : ℤ) * Nat.gcdB P Q :=
    Nat.gcd_eq_gcd_ab P Q
  rw [hcop, Nat.cast_one] at hb
  -- One solution (y0, x0) = (v z, -u z)
  set y0 : ℤ := Nat.gcdB P Q * z with hy0
  set x0 : ℤ := -(Nat.gcdA P Q * z) with hx0
  have hsol : (Q : ℤ) * y0 - (P : ℤ) * x0 = z := by
    rw [hy0, hx0]
    calc (Q : ℤ) * (Nat.gcdB P Q * z) - (P : ℤ) * (-(Nat.gcdA P Q * z))
        = ((P : ℤ) * Nat.gcdA P Q + (Q : ℤ) * Nat.gcdB P Q) * z := by ring
      _ = z := by rw [← hb, one_mul]
  -- Shift by multiples of (P, Q)
  set t : ℤ := |y0| + |x0| + 1 with ht
  have ht0 : 0 ≤ t := by positivity
  have hPz : (1 : ℤ) ≤ P := by exact_mod_cast hP
  have hQz : (1 : ℤ) ≤ Q := by exact_mod_cast hQ
  have hy : 1 ≤ y0 + (P : ℤ) * t := by
    have h1 : t ≤ (P : ℤ) * t := by nlinarith
    have h2 : -y0 ≤ |y0| := neg_le_abs y0
    have h3 : 0 ≤ |x0| := abs_nonneg x0
    linarith
  have hx : 1 ≤ x0 + (Q : ℤ) * t := by
    have h1 : t ≤ (Q : ℤ) * t := by nlinarith
    have h2 : -x0 ≤ |x0| := neg_le_abs x0
    have h3 : 0 ≤ |y0| := abs_nonneg y0
    linarith
  refine ⟨(y0 + (P : ℤ) * t).toNat, (x0 + (Q : ℤ) * t).toNat, ⟨by omega, by omega⟩, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  linear_combination hsol

end Collatz.Buchi.R3.LexMax
