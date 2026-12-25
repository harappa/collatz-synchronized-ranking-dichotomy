import CollatzProof.Buchi.R3.F12.Defs
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Module `F12.F0D` of `R3/F12` (real numbers)

Proves lemmas on real numbers.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F12

open Collatz.Buchi Collatz.Buchi.TopShort

/-! ### `F12.irr_logb_two` and `F12.irr_logb_two_thirds` -/

/-- If `k^a = 2^b` (`a ≥ 1`), then `k` is a power of 2. -/
private lemma f0cd_pow_two_of_pow_eq {k a b : ℕ} (ha : 1 ≤ a) (h : k ^ a = 2 ^ b) :
    ∃ e, k = 2 ^ e := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h
    exact absurd h.symm (by positivity)
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hk0 (fun {d} hd hdk => ?_)⟩
  have : d ∣ 2 ^ b := h ▸ dvd_pow hdk (by omega)
  exact (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow this)

/-- Multiplying a rational number `q` by its denominator gives its numerator. -/
private lemma f0cd_den_mul (q : ℚ) : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
  have h := congrArg (fun r : ℚ => (r : ℝ)) (Rat.mul_den_eq_num q)
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
  rw [mul_comm]; exact h

/-- **`F12.irr_logb_two` and `F12.irr_logb_two_thirds`**: if $k$ is not a power of 2, then $\log_k 2$ is irrational. $\log_k(2/3)$ is irrational for every $k \ge 2$. -/
theorem irr_logb_two {k : ℕ} (hk : NotPowTwo k) : Irrational (Real.logb k 2) := by
  obtain ⟨hk2, hkp⟩ := hk
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk2
  have hlk : 0 < Real.log k := Real.log_pos hk1
  rintro ⟨q, hq⟩
  have hpos : 0 < Real.logb k 2 := Real.logb_pos hk1 (by norm_num)
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := hq ▸ hpos
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, q.num = n :=
    ⟨q.num.toNat, (Int.toNat_of_nonneg (Rat.num_pos.mpr hq0).le).symm⟩
  have hn1 : 1 ≤ n := by
    have := Rat.num_pos.mpr hq0
    rw [hn] at this
    exact_mod_cast this
  have h1 := f0cd_den_mul q
  rw [hq, hn, Real.logb, Int.cast_natCast] at h1
  -- den * log 2 = n * log k
  have h2 : (q.den : ℝ) * Real.log 2 = n * Real.log k := by
    field_simp at h1
    linarith
  have h3 : Real.log ((2 : ℝ) ^ q.den) = Real.log ((k : ℝ) ^ n) := by
    rw [Real.log_pow, Real.log_pow, h2]
  have h4 : (2 : ℝ) ^ q.den = (k : ℝ) ^ n :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h3
  have h5 : k ^ n = 2 ^ q.den := by exact_mod_cast h4.symm
  obtain ⟨e, he⟩ := f0cd_pow_two_of_pow_eq hn1 h5
  exact hkp e he

theorem irr_logb_two_thirds {k : ℕ} (hk : 2 ≤ k) : Irrational (Real.logb k (2 / 3)) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hlk : 0 < Real.log k := Real.log_pos hk1
  rintro ⟨q, hq⟩
  have hneg : Real.logb k (2 / 3) < 0 := Real.logb_neg hk1 (by norm_num) (by norm_num)
  have hq0 : q < 0 := by
    have : (q : ℝ) < 0 := hq ▸ hneg
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, q.num = -(n : ℤ) :=
    ⟨(-q.num).toNat, by rw [Int.toNat_of_nonneg (by linarith [Rat.num_neg.mpr hq0])]; ring⟩
  have h1 := f0cd_den_mul q
  rw [hq, hn, Real.logb] at h1
  push_cast at h1
  have h2 : (q.den : ℝ) * Real.log (2 / 3) = -(n * Real.log k) := by
    field_simp at h1
    linarith
  have h3 : Real.log (((2 : ℝ) / 3) ^ q.den * (k : ℝ) ^ n) = 0 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, h2]
    ring
  have h4 : ((2 : ℝ) / 3) ^ q.den * (k : ℝ) ^ n = 1 :=
    Real.eq_one_of_pos_of_log_eq_zero (by positivity) h3
  have h5 : (2 : ℝ) ^ q.den * (k : ℝ) ^ n = 3 ^ q.den := by
    rw [div_pow] at h4
    field_simp at h4
    linarith
  have h6 : 2 ^ q.den * k ^ n = 3 ^ q.den := by exact_mod_cast h5
  have hd : 2 ∣ 3 ^ q.den := by
    rw [← h6]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 q.den_pos.ne') _
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd
  omega

/-! ### `F12.rot` -/

/-- **`F12.rot`** (irrational rotation, along an arithmetic progression): if $\alpha$ is irrational, then $\{c + t\alpha\}$
visits every open interval $(a, b) \subseteq [0, 1]$ for arbitrarily large $t$.
The proof makes a small positive step with `Real.exists_int_int_abs_mul_sub_le` (Dirichlet) and keeps adding that step. -/
theorem rot {α : ℝ} (hα : Irrational α) (c a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (T0 : ℕ) :
    ∃ t, T0 ≤ t ∧ Int.fract (c + t * α) ∈ Set.Ioo a b := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / (b - a) < N := exists_nat_gt _
  have hba : 0 < b - a := by linarith
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  obtain ⟨k, hk0, -, hk⟩ := Real.exists_nat_abs_mul_sub_round_le α hNpos
  set j : ℤ := round ((k : ℝ) * α) with hj
  set δ : ℝ := (k : ℝ) * α - j with hδ
  have hδ0 : δ ≠ 0 := by
    intro h
    have hirr : Irrational ((k : ℝ) * α) := hα.natCast_mul (by omega)
    exact hirr.ne_int j (by linarith)
  have hδs : |δ| < b - a := by
    refine lt_of_le_of_lt hk ?_
    have hN1 : (1 : ℝ) / (b - a) < N + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hba] at hN1
    linarith
  set x0 := Int.fract (c + T0 * α) with hx0
  have hx0lo : 0 ≤ x0 := Int.fract_nonneg _
  have hx0hi : x0 < 1 := Int.fract_lt_one _
  have key : ∀ n : ℕ, Int.fract (c + ((T0 + k * n : ℕ) : ℝ) * α) = Int.fract (x0 + n * δ) := by
    intro n
    have e : c + ((T0 + k * n : ℕ) : ℝ) * α =
        (x0 + n * δ) + ((⌊c + T0 * α⌋ + n * j : ℤ) : ℝ) := by
      rw [hx0, hδ, ← Int.self_sub_floor]
      push_cast
      ring
    rw [e, Int.fract_add_intCast]
  suffices h : ∃ n : ℕ, ∃ i : ℤ, a + i < x0 + n * δ ∧ x0 + n * δ < b + i by
    obtain ⟨n, i, h1, h2⟩ := h
    refine ⟨T0 + k * n, by omega, ?_⟩
    rw [key]
    have hf : Int.fract (x0 + n * δ) = x0 + n * δ - i := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, i, by ring⟩
    rw [hf]
    exact ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hδ0 with hneg | hpos
  · -- δ < 0: aim at the interval (a - 1, b - 1)
    have hd : 0 < -δ := by linarith
    have hds : -δ < b - a := by rw [abs_of_neg hneg] at hδs; exact hδs
    have h1 := Nat.lt_floor_add_one ((x0 - (b - 1)) / (-δ))
    have h2 := Nat.floor_le (div_nonneg (by linarith) hd.le : 0 ≤ (x0 - (b - 1)) / (-δ))
    generalize ⌊(x0 - (b - 1)) / (-δ)⌋₊ = F at h1 h2
    rw [div_lt_iff₀ hd] at h1
    rw [le_div_iff₀ hd] at h2
    refine ⟨F + 1, -1, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  · -- δ > 0: aim at the interval (a + 1, b + 1)
    have hds : δ < b - a := by rw [abs_of_pos hpos] at hδs; exact hδs
    have h1 := Nat.lt_floor_add_one ((a + 1 - x0) / δ)
    have h2 := Nat.floor_le (div_nonneg (by linarith) hpos.le : 0 ≤ (a + 1 - x0) / δ)
    generalize ⌊(a + 1 - x0) / δ⌋₊ = F at h1 h2
    rw [div_lt_iff₀ hpos] at h1
    rw [le_div_iff₀ hpos] at h2
    refine ⟨F + 1, 1, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith

/-! ### `F12.mant` -/

/-- **`F12.mant`** (the mantissa window): for $X \ge p \ge 1$,
"$X$ begins with $p$ and $\lvert X\rvert \equiv \nu \pmod g$" is equivalent to
$\{(\log_kX - \log_kp - (\nu - \lvert p\rvert))/g\} < \log_k(1 + 1/p)/g$. -/
theorem mant {k : ℕ} (hk : 3 ≤ k) {p X g ν : ℕ} (hp : 1 ≤ p) (hpX : p ≤ X) (hg : 1 ≤ g) :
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
  -- the two ends of the window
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
  -- lower bound ε - 1 ≤ θ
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
  -- upper bound θ < 1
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
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h := (Real.logb_le_logb hkR (by positivity) hk0R).mpr h1
    rwa [Real.logb_self_eq_one hkR] at h
  -- split the contents of the window into θ and an integer n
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

end Collatz.Buchi.R3.F12
