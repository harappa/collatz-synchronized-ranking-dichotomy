/- Proofs adapted from `F12` (no `sorry`). -/
import CollatzProof.Buchi.R3.H7.Defs

/-!
# The module `U_W` of `H7`

The window lemma `mant2` of the written proof (the mantissa window): `mant` of `F12` (`F0D.lean`, hypothesis `3 ≤ k`) **in the same form with the hypothesis
weakened to `2 ≤ k`**. Downstream: the module `U_T` (the window of `target_pow2`), the module `U_E1` (`f1b1_window2` for base 2),
the module `U_B0` (optional).

Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H7.UW`.


**This module contains a copy without `sorry`**: in the proof of `mant` of `F12`, `3 ≤ k` is used only at one place,
"$\varepsilon := \log_k(1 + 1/p) \le 1$" (for $1 + 1/p \le k$), and `2 ≤ k` suffices there. Only that line was changed.

-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H7

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.F12

/-- **The window lemma `mant2`** (the `2 ≤ k` version of `mant`). For $p \le X$, "$X$ begins with $p$ and $\lvert X\rvert \equiv \nu \pmod g$" is equivalent to
"$\{(\log_k X - \log_k p - (\nu - \lvert p\rvert))/g\} < \log_k(1 + 1/p)/g$". -/
theorem mant2 {k : ℕ} (hk : 2 ≤ k) {p X g ν : ℕ} (hp : 1 ≤ p) (hpX : p ≤ X) (hg : 1 ≤ g) :
    (StartsWith k p X ∧ nd k X % g = ν % g) ↔
      Int.fract ((Real.logb k X - Real.logb k p - ((ν : ℝ) - nd k p)) / g) <
        Real.logb k (1 + 1 / (p : ℝ)) / g := by
  have hk1 : 1 < k := by omega
  have hkR : (1 : ℝ) < k := by exact_mod_cast hk1
  have hk0R : (0 : ℝ) < k := by linarith
  have hX0 : X ≠ 0 := by omega
  have hp0 : p ≠ 0 := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have hXR : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX0
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  set a := Nat.log k X with ha
  set b := Nat.log k p with hb
  have hndX : nd k X = a + 1 := Nat.length_digits k X hk1 hX0
  have hndp : nd k p = b + 1 := Nat.length_digits k p hk1 hp0
  have hba : b ≤ a := Nat.log_mono_right hpX
  have hXlo : k ^ a ≤ X := Nat.pow_log_le_self k hX0
  have hXhi : X < k ^ (a + 1) := Nat.lt_pow_succ_log_self hk1 X
  have hplo : k ^ b ≤ p := Nat.pow_log_le_self k hp0
  have hphi : p < k ^ (b + 1) := Nat.lt_pow_succ_log_self hk1 p
  set L := a - b with hL
  have haL : a = b + L := by omega
  set θ : ℝ := Real.logb k X - Real.logb k p - L with hθ
  set ε : ℝ := Real.logb k (1 + 1 / (p : ℝ)) with hε
  have hlk : ∀ u : ℝ, 0 < u → ∀ M : ℕ, Real.logb k (u * (k : ℝ) ^ M) = Real.logb k u + M := by
    intro u hu M
    rw [Real.logb_mul hu.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one hkR, mul_one]
  have hεe : ε = Real.logb k ((p : ℝ) + 1) - Real.logb k p := by
    rw [hε, show (1 + 1 / (p : ℝ)) = ((p : ℝ) + 1) / p by field_simp,
      Real.logb_div (by positivity) hpR.ne']
  -- The two ends of the window
  have hE1 : 0 ≤ θ ↔ p * k ^ L ≤ X := by
    have h := Real.logb_le_logb hkR (show (0 : ℝ) < (p : ℝ) * (k : ℝ) ^ L by positivity) hXR
    rw [hlk _ hpR] at h
    have h2 : ((p * k ^ L : ℕ) : ℝ) ≤ X ↔ p * k ^ L ≤ X := Nat.cast_le
    push_cast at h2
    rw [← h2, ← h, hθ]
    constructor <;> intro <;> linarith
  have hE2 : θ < ε ↔ X < (p + 1) * k ^ L := by
    have h := Real.logb_lt_logb_iff hkR hXR
      (show (0 : ℝ) < ((p : ℝ) + 1) * (k : ℝ) ^ L by positivity)
    rw [hlk _ (by positivity)] at h
    have h2 : (X : ℝ) < (((p + 1) * k ^ L : ℕ) : ℝ) ↔ X < (p + 1) * k ^ L := Nat.cast_lt
    push_cast at h2
    rw [← h2, ← h, hθ, hεe]
    constructor <;> intro <;> linarith
  -- The lower estimate ε - 1 ≤ θ
  have hB1 : ε - 1 ≤ θ := by
    have hn : (p + 1) * k ^ L ≤ X * k := by
      have h1 : p + 1 ≤ k ^ (b + 1) := hphi
      calc (p + 1) * k ^ L ≤ k ^ (b + 1) * k ^ L := Nat.mul_le_mul_right _ h1
        _ = k ^ a * k := by rw [haL]; ring
        _ ≤ X * k := Nat.mul_le_mul_right _ hXlo
    have hnR : ((p : ℝ) + 1) * (k : ℝ) ^ L ≤ (X : ℝ) * (k : ℝ) ^ 1 := by
      rw [pow_one]; exact_mod_cast hn
    have h := (Real.logb_le_logb hkR (by positivity) (by positivity)).mpr hnR
    rw [hlk _ (by positivity), hlk _ hXR] at h
    rw [hθ, hεe]
    push_cast at h
    linarith
  -- The upper estimate θ < 1
  have hB2 : θ < 1 := by
    have hn : X < p * k ^ (L + 1) := by
      calc X < k ^ (a + 1) := hXhi
        _ = k ^ b * k ^ (L + 1) := by rw [haL, ← pow_add]; ring_nf
        _ ≤ p * k ^ (L + 1) := Nat.mul_le_mul_right _ hplo
    have hnR : (X : ℝ) < (p : ℝ) * (k : ℝ) ^ (L + 1) := by exact_mod_cast hn
    have h := (Real.logb_lt_logb_iff hkR hXR (by positivity)).mpr hnR
    rw [hlk _ hpR] at h
    rw [hθ]
    push_cast at h
    linarith
  -- ε ≤ 1
  have hB3 : ε ≤ 1 := by
    have h1 : 1 + 1 / (p : ℝ) ≤ k := by
      have : 1 / (p : ℝ) ≤ 1 := by
        rw [div_le_one hpR]; exact_mod_cast hp
      -- Change in the copy: `F12` has `(3 : ℝ) ≤ k`. Only $1 + 1/p \le k$ is needed here, so `2 ≤ k` suffices.
      have hk3 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h := (Real.logb_le_logb hkR (by positivity) hk0R).mpr h1
    rwa [Real.logb_self_eq_one hkR] at h
  -- Split the content of the window into θ and an integer n
  set n : ℤ := (a : ℤ) + 1 - ν with hn
  have hinner : (Real.logb k X - Real.logb k p - ((ν : ℝ) - nd k p)) / g = (θ + n) / g := by
    rw [hndp, hθ, hn, hL]
    push_cast [Nat.cast_sub hba]
    ring
  rw [hinner]
  constructor
  · rintro ⟨⟨w, hw, hXw⟩, hmod⟩
    have hwlt : Nat.ofDigits k w < k ^ w.length := Nat.ofDigits_lt_base_pow_length hk1 hw
    have hX1 : p * k ^ w.length ≤ X := by rw [hXw, wv, mul_comm p]; exact Nat.le_add_right _ _
    have hX2 : X < (p + 1) * k ^ w.length := by rw [hXw, wv]; nlinarith
    have hlen : a = b + w.length := by
      rw [ha]
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · calc k ^ (b + w.length) = k ^ b * k ^ w.length := pow_add _ _ _
          _ ≤ p * k ^ w.length := Nat.mul_le_mul_right _ hplo
          _ ≤ X := hX1
      · calc X < (p + 1) * k ^ w.length := hX2
          _ ≤ k ^ (b + 1) * k ^ w.length := Nat.mul_le_mul_right _ hphi
          _ = k ^ (b + w.length + 1) := by rw [← pow_add]; ring_nf
    have hLw : L = w.length := by omega
    have hθ0 : 0 ≤ θ := hE1.mpr (by rw [hLw]; exact hX1)
    have hθε : θ < ε := hE2.mpr (by rw [hLw]; exact hX2)
    have hmod' : nd k X ≡ ν [MOD g] := hmod
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd.mp hmod')
    rw [hndX] at hm
    have hnm : n = -((g : ℤ) * m) := by rw [hn]; push_cast at hm ⊢; linarith
    have hf : Int.fract ((θ + n) / g) = θ / g := by
      rw [Int.fract_eq_iff]
      refine ⟨div_nonneg hθ0 hgR.le, ?_, -m, ?_⟩
      · rw [div_lt_one hgR]
        have : (1 : ℝ) ≤ g := by exact_mod_cast hg
        linarith
      · rw [hnm]; push_cast; field_simp; ring
    rw [hf]
    exact div_lt_div_of_pos_right hθε hgR
  · intro hlt
    set y := (θ + n) / g with hy
    set m := ⌊y⌋ with hm
    have hfl : (m : ℝ) ≤ y := Int.floor_le y
    have hfr : Int.fract y = y - m := (Int.self_sub_floor y).symm
    rw [hfr] at hlt
    have hgy : (g : ℝ) * y = θ + n := by rw [hy]; field_simp
    have hlo : (g : ℝ) * m ≤ θ + n := by rw [← hgy]; exact mul_le_mul_of_nonneg_left hfl hgR.le
    have hhi : θ + n < (g : ℝ) * m + ε := by
      have := mul_lt_mul_of_pos_left hlt hgR
      have e : (g : ℝ) * (ε / g) = ε := by field_simp
      rw [mul_sub, e] at this
      linarith
    have hn1 : (n : ℝ) < (g : ℝ) * m + 1 := by linarith
    have hn2 : (g : ℝ) * m - 1 < n := by linarith
    have hn1' : n < (g : ℤ) * m + 1 := by exact_mod_cast hn1
    have hn2' : (g : ℤ) * m - 1 < n := by exact_mod_cast hn2
    have hneq : n = (g : ℤ) * m := by omega
    have hnR : (n : ℝ) = (g : ℝ) * m := by rw [hneq]; push_cast; ring
    have hθ0 : 0 ≤ θ := by linarith
    have hθε : θ < ε := by linarith
    have hX1 := hE1.mp hθ0
    have hX2 := hE2.mp hθε
    refine ⟨⟨lw k L (X - p * k ^ L), lw_dig (by omega) L _, ?_⟩, ?_⟩
    · rw [wv, lw_length, ofDigits_lw (by omega)]
      have hlt' : X - p * k ^ L < k ^ L := by
        have : (p + 1) * k ^ L = p * k ^ L + k ^ L := by ring
        omega
      rw [Nat.mod_eq_of_lt hlt']
      rw [mul_comm (k ^ L) p]
      omega
    · show nd k X ≡ ν [MOD g]
      rw [hndX, Nat.modEq_iff_dvd]
      refine ⟨-m, ?_⟩
      rw [hn] at hneq
      push_cast
      linarith

end Collatz.Buchi.R3.H7
