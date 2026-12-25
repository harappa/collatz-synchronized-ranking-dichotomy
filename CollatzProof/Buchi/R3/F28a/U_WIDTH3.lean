/-
Implementation of module `U_WIDTH3` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: (1)–(5) of the lemma of module `U_WIDTH3` in the written proof.
It uses module `U_GAMMA` (`delta2_spec`, `delta2_le`, `delta2_pos`, `mDagger_spec`, `gamma_m_lt`, `gammaA_thm`) and
module `U_DIO2A` (`dio_scale`, `dio_matveev`).
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.F28a.UWIDTH3`.
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.F28a.U_GAMMA
import CollatzProof.Buchi.R3.F28a.U_DIO2A
import CollatzProof.Buchi.R3.ChainDio.U_DioB

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

namespace UWIDTH3

/-- $\ln 3 > 1$ ($e < 3$: `Real.exp_bound'` with $n = 3$). -/
theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- At the minimizing $n$, $3^n \le 3\cdot2^m$ and $2^m \le 3\cdot3^n$ (compare with $n \pm 1$). -/
theorem min_ratio {m n : ℕ} (hn : delta2 m = Int.natAbs ((2 : ℤ) ^ m - 3 ^ n)) :
    (3 : ℤ) ^ n ≤ 3 * 2 ^ m ∧ (2 : ℤ) ^ m ≤ 3 * 3 ^ n := by
  have hz : ((delta2 m : ℕ) : ℤ) = |(2 : ℤ) ^ m - 3 ^ n| := by rw [hn, Int.natCast_natAbs]
  have hle : ∀ k : ℕ, ((delta2 m : ℕ) : ℤ) ≤ |(2 : ℤ) ^ m - 3 ^ k| := fun k => by
    rw [← Int.natCast_natAbs]; exact_mod_cast delta2_le m k
  have h2 : (0 : ℤ) < 2 ^ m := by positivity
  constructor
  · by_contra hc
    replace hc := not_le.mp hc
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp only [pow_zero] at hc
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have e : (3 : ℤ) ^ (k + 1) = 3 * 3 ^ k := by ring
      rw [e] at hc hz
      have h3 : (0 : ℤ) < 3 ^ k := by positivity
      have h1 := hle k
      rw [hz, abs_of_neg (show (2 : ℤ) ^ m - 3 * 3 ^ k < 0 by linarith),
        abs_of_neg (show (2 : ℤ) ^ m - 3 ^ k < 0 by linarith)] at h1
      linarith
  · by_contra hc
    replace hc := not_le.mp hc
    have h3 : (0 : ℤ) < 3 ^ n := by positivity
    have h1 := hle (n + 1)
    have e : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by ring
    rw [e, hz, abs_of_pos (show (0 : ℤ) < 2 ^ m - 3 ^ n by linarith),
      abs_of_pos (show (0 : ℤ) < 2 ^ m - 3 * 3 ^ n by linarith)] at h1
    linarith

/-- If $w \ge 1/3$ and $w \ne 1$, then $\lvert\ln w\rvert/\ln3 < 3\lvert 1 - w\rvert$
(from $\lvert\ln w\rvert \le 3\lvert 1 - w\rvert$ and $\ln 3 > 1$; in place of $3^t - 1 \ge t\ln3$ and the mean value theorem in (1) of the written proof). -/
theorem abs_log_div_lt {w : ℝ} (hw0 : 0 < w) (hw1 : 1 / 3 ≤ w) (hw : w ≠ 1) :
    |Real.log w| / Real.log 3 < 3 * |1 - w| := by
  have l3 := one_lt_log_three
  have hpos : 0 < |1 - w| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hw))
  have hle : |Real.log w| ≤ 3 * |1 - w| := by
    rcases le_or_gt 1 w with h | h
    · have h0 : 0 ≤ Real.log w := Real.log_nonneg h
      rw [abs_of_nonneg h0, abs_of_nonpos (by linarith)]
      have := Real.log_le_sub_one_of_pos hw0
      linarith
    · have h0 : Real.log w < 0 := Real.log_neg hw0 h
      rw [abs_of_neg h0, abs_of_pos (by linarith)]
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hw0)
      rw [Real.log_inv] at h1
      have hinv : w⁻¹ - 1 ≤ 3 * (1 - w) := by
        rw [inv_eq_one_div, div_sub_one (ne_of_gt hw0), div_le_iff₀ hw0]
        nlinarith [mul_nonneg (sub_nonneg.2 h.le) (by linarith : (0 : ℝ) ≤ 3 * w - 1)]
      linarith
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- $m_\dagger \ge 1$: $M = 0$ would require $\kappa_0\log_2 e \le 1/2$ at $m = 1$, but $\kappa_0 \ge 1$ and $\log_2 e > 1$. -/
theorem one_le_mDagger : 1 ≤ mDagger := by
  by_contra h
  have h0 : mDagger = 0 := by omega
  have hs := mDagger_spec 1 (by omega)
  simp only [Nat.cast_one, mul_one] at hs
  have hk := one_le_kappa0
  have he2 : 2 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  have hl2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact he2
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlb : 1 < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp, lt_div_iff₀ hl2p]; linarith
  nlinarith

/-- $\max(m_\dagger, 2\log_2(3x)) \ge 1$. -/
theorem one_le_M (x : ℕ) : (1 : ℝ) ≤ max (mDagger : ℝ) (2 * Real.logb 2 (3 * x)) :=
  le_trans (by exact_mod_cast one_le_mDagger) (le_max_left _ _)

/-- $W_a(x) > 1$ ($\log_2(3a) \ge \log_23 > 3/2$, and the second term is nonnegative). -/
theorem one_lt_Wa {a : ℕ} (ha : 1 ≤ a) (x : ℕ) : 1 < Wa a x := by
  unfold Wa
  have hk : 0 ≤ kappa0 := le_trans zero_le_one one_le_kappa0
  have he1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h3a : Real.logb 2 3 ≤ Real.logb 2 (3 * a) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have h3 := (ChainDio.UDioB.logb_two_three_bounds).1
  have hM := one_le_M x
  have hlog : 0 ≤ Real.logb 2 (Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x))) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have := mul_nonneg hk hlog
  linarith

/-- $\omega_a(x) > 1$ ($12a\ln3 > 1$, $eW_a > 1$, $D > 1$). -/
theorem one_lt_omegaA {D a : ℕ} (hD : 8 ≤ D) (ha : 1 ≤ a) (x : ℕ) : 1 < omegaA D a x := by
  unfold omegaA
  have hk : 0 ≤ kappa0 := le_trans zero_le_one one_le_kappa0
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (by omega : 1 < D)
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have l3 := one_lt_log_three
  have he1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hW := one_lt_Wa ha x
  have h1 : 0 < Real.logb D (12 * a * Real.log 3) :=
    Real.logb_pos hD1 (by nlinarith)
  have h2 : 0 ≤ Real.logb D (Real.exp 1 * Wa a x) := Real.logb_nonneg hD1 (by nlinarith)
  have := mul_nonneg hk h2
  linarith

/-- The lower bound $y_i \ge D^{i+1}(x+1)$ for the sequence ($y^{(k)} \ge D^k(x+1)$ in (3) of the written proof, with indices starting from 0). -/
theorem chain_lower {D x w : ℕ} {y : ℕ → ℕ} (hY0 : ∀ i, i < w → D * (x + 1) ≤ y i)
    (hsep : ∀ i, i + 1 < w → D * (y i + 1) ≤ y (i + 1)) :
    ∀ i, i < w → D ^ (i + 1) * (x + 1) ≤ y i := by
  intro i
  induction i with
  | zero => intro h; simpa using hY0 0 h
  | succ k ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := hsep k h
    calc D ^ (k + 1 + 1) * (x + 1) = D * (D ^ (k + 1) * (x + 1)) := by ring
      _ ≤ D * y k := Nat.mul_le_mul_left D h1
      _ ≤ D * (y k + 1) := Nat.mul_le_mul_left D (by omega)
      _ ≤ y (k + 1) := h2

/-- The end of (3) of the written proof: if $\delta(m) \le x$, $y/2 \le a2^m$, and $D^j(x+1) \le y$, then $3\delta(m)/2^m < 6aD^{-j}$. -/
theorem dist_bound {D a x m j : ℕ} (hD : 1 ≤ D) (hδ : delta2 m ≤ x) {yv : ℝ}
    (hya : yv / 2 ≤ a * (2 : ℝ) ^ m) (hyD : (D : ℝ) ^ j * (x + 1) ≤ yv) :
    3 * (delta2 m : ℝ) / (2 : ℝ) ^ m < 6 * a / (D : ℝ) ^ j := by
  have hDj : (0 : ℝ) < (D : ℝ) ^ j := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hδx : (delta2 m : ℝ) ≤ x := by exact_mod_cast hδ
  have hδ0 : (0 : ℝ) ≤ delta2 m := Nat.cast_nonneg _
  rw [div_lt_div_iff₀ h2 hDj]
  have t1 : 3 * (delta2 m : ℝ) * (D : ℝ) ^ j ≤ 3 * x * (D : ℝ) ^ j := by
    have := mul_le_mul_of_nonneg_right hδx hDj.le
    linarith
  nlinarith

/-- If $1 \le c$ and $e \le z$, then $\ln(cz) \le (\ln c + 1)\ln z$. -/
theorem log_mul_le {c z : ℝ} (hc : 1 ≤ c) (hz : Real.exp 1 ≤ z) :
    Real.log (c * z) ≤ (Real.log c + 1) * Real.log z := by
  have hz0 : 0 < z := lt_of_lt_of_le (Real.exp_pos 1) hz
  have hlz : 1 ≤ Real.log z := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hz
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  rw [Real.log_mul (by linarith) (ne_of_gt hz0)]
  nlinarith [mul_le_mul_of_nonneg_left hlz hlc]

/-- $W_a$ is nondecreasing in $x$. -/
theorem Wa_mono {a : ℕ} {x x' : ℕ} (hxx' : x ≤ x') : Wa a x ≤ Wa a x' := by
  unfold Wa
  have hk : 0 ≤ kappa0 := le_trans zero_le_one one_le_kappa0
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hl : Real.logb 2 (3 * x) ≤ Real.logb 2 (3 * x') := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, mul_zero, Real.logb_zero]
      rcases Nat.eq_zero_or_pos x' with h0' | h0'
      · subst h0'; simp
      · have : (1 : ℝ) ≤ x' := by exact_mod_cast h0'
        exact Real.logb_nonneg (by norm_num) (by linarith)
    · have : (1 : ℝ) ≤ x := by exact_mod_cast h0
      have : (x : ℝ) ≤ x' := by exact_mod_cast hxx'
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hM : max (mDagger : ℝ) (2 * Real.logb 2 (3 * x)) ≤
      max (mDagger : ℝ) (2 * Real.logb 2 (3 * x')) := max_le_max le_rfl (by linarith)
  have hM1 := one_le_M x
  have hlog : Real.logb 2 (Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x))) ≤
      Real.logb 2 (Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x'))) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hM he.le)
  have := mul_le_mul_of_nonneg_left hlog hk
  linarith

end UWIDTH3

/-- (1) of the lemma of module `U_WIDTH3`: $\lVert m\theta\rVert < 3\delta(m)/2^m$ ($\theta = \log_32$, $m \ge 1$).
At the minimizing $n$, $w := 3^n/2^m \in [1/3, 3]$, $m\theta - n = -\ln w/\ln3$, and $\delta(m) = 2^m\lvert 1 - w\rvert$. -/
theorem width3_dist {m : ℕ} (hm : 1 ≤ m) :
    ∃ p : ℤ, |(m : ℝ) * Real.logb 3 2 - p| < 3 * (delta2 m : ℝ) / (2 : ℝ) ^ m := by
  obtain ⟨n, hn⟩ := delta2_spec m
  obtain ⟨-, hr2⟩ := UWIDTH3.min_ratio hn
  refine ⟨n, ?_⟩
  have hA : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hr2' : (2 : ℝ) ^ m ≤ 3 * 3 ^ n := by exact_mod_cast hr2
  have hδR : (delta2 m : ℝ) = |(2 : ℝ) ^ m - 3 ^ n| := by
    have hz : ((delta2 m : ℕ) : ℤ) = |(2 : ℤ) ^ m - 3 ^ n| := by rw [hn, Int.natCast_natAbs]
    have h' : (((delta2 m : ℕ) : ℤ) : ℝ) = ((|(2 : ℤ) ^ m - 3 ^ n| : ℤ) : ℝ) := by rw [hz]
    push_cast at h'
    exact h'
  have hδpos : (0 : ℝ) < delta2 m := by exact_mod_cast (delta2_pos hm)
  set w := (3 : ℝ) ^ n / (2 : ℝ) ^ m with hw
  have hw0 : 0 < w := by positivity
  have hw1 : 1 / 3 ≤ w := by rw [hw, le_div_iff₀ hA]; linarith
  have hδw : (delta2 m : ℝ) = (2 : ℝ) ^ m * |1 - w| := by
    rw [hδR, hw]
    have e : (2 : ℝ) ^ m - 3 ^ n = (2 : ℝ) ^ m * (1 - 3 ^ n / 2 ^ m) := by field_simp
    rw [e, abs_mul, abs_of_pos hA]
  have hw1' : w ≠ 1 := by
    intro h1
    rw [h1, sub_self, abs_zero, mul_zero] at hδw
    linarith
  have l3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogw : Real.log w = (n : ℝ) * Real.log 3 - (m : ℝ) * Real.log 2 := by
    rw [hw, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have heq : (m : ℝ) * Real.logb 3 2 - ((n : ℤ) : ℝ) = -(Real.log w / Real.log 3) := by
    rw [hlogw, Real.logb]; push_cast; field_simp; ring
  rw [heq, abs_neg, abs_div, abs_of_pos l3p, hδw]
  have h := UWIDTH3.abs_log_div_lt hw0 hw1 hw1'
  have e2 : 3 * ((2 : ℝ) ^ m * |1 - w|) / (2 : ℝ) ^ m = 3 * |1 - w| := by field_simp
  rw [e2]
  exact h

/-- **The lemma of module `U_WIDTH3`**. $w \le 1$ is trivial since $\omega_a > 1$. For $w \ge 2$, for the witnesses $m_1 < m_2$ of the last two terms
$y_k, y_{k+1}$ (indices from 0, $w = k + 2$), $d := m_2 - m_1$ satisfies
$\lVert d\theta\rVert < 12aD^{-(k+1)}$ ((1)(3)(4)) and $d < W_a(x)$ ((5): $2^{m_1} > x/a$, `F28a.gammaA_stmt`, `gamma_m_lt`), and
Matveev (`dio_matveev`) gives $D^{k+1} < 12a\ln3\,(eW_a(x))^{\kappa_0}$. -/
theorem width3_thm : width3_stmt := by
  intro hM D a b ha hb0 hD hbD x hx w y hY hsep
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (by omega : 1 < D)
  have hDR : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hk1 := one_le_kappa0
  have hk : 0 ≤ kappa0 := by linarith
  rcases Nat.lt_or_ge w 2 with hw | hw
  · have h1 := UWIDTH3.one_lt_omegaA hD ha x
    have : (w : ℝ) ≤ 1 := by exact_mod_cast (by omega : w ≤ 1)
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
  have hlow := UWIDTH3.chain_lower (fun i hi => (hY i hi).1) hsep
  obtain ⟨hy1, m₁, hm₁, hδ₁, hb₁⟩ := hY k (by omega)
  obtain ⟨hy2, m₂, hm₂, hδ₂, hb₂⟩ := hY (k + 1) (by omega)
  have hs := hsep k (by omega)
  have hl1 := hlow k (by omega)
  have hl2 := hlow (k + 1) (by omega)
  have hb' : b ≤ (D : ℝ) / 2 := by linarith
  obtain ⟨s1l, s1u⟩ := dio_scale hb0 hb' hy1 hb₁
  obtain ⟨s2l, _s2u⟩ := dio_scale hb0 hb' hy2 hb₂
  have hl1R : (D : ℝ) ^ (k + 1) * (x + 1) ≤ y k := by exact_mod_cast hl1
  have hl2R : (D : ℝ) ^ (k + 1 + 1) * (x + 1) ≤ y (k + 1) := by exact_mod_cast hl2
  have hsR : (D : ℝ) * (y k + 1) ≤ y (k + 1) := by exact_mod_cast hs
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hyk0 : (0 : ℝ) ≤ y k := Nat.cast_nonneg _
  -- $m_1 < m_2$: $a2^{m_2} \ge y_{k+1}/2 \ge D(y_k + 1)/2 > 4y_k \ge \tfrac83a2^{m_1}$
  have hmlt : m₁ < m₂ := by
    have h8 : 8 * ((y k : ℝ) + 1) ≤ (D : ℝ) * (y k + 1) :=
      mul_le_mul_of_nonneg_right hDR (by linarith)
    have h2m1 : (0 : ℝ) < (2 : ℝ) ^ m₁ := by positivity
    have : (a : ℝ) * (2 : ℝ) ^ m₁ < a * (2 : ℝ) ^ m₂ := by nlinarith
    have h' : (2 : ℝ) ^ m₁ < (2 : ℝ) ^ m₂ := lt_of_mul_lt_mul_left this (by linarith)
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h'
  obtain ⟨d, rfl⟩ : ∃ d, m₂ = m₁ + d := ⟨m₂ - m₁, by omega⟩
  have hd1 : 1 ≤ d := by omega
  -- (1)(3): $\lVert m\theta\rVert < 6aD^{-j}$
  obtain ⟨p₁, hp₁⟩ := width3_dist hm₁
  obtain ⟨p₂, hp₂⟩ := width3_dist hm₂
  have hq₁ := UWIDTH3.dist_bound (by omega : 1 ≤ D) hδ₁ s1l hl1R
  have hq₂ := UWIDTH3.dist_bound (by omega : 1 ≤ D) hδ₂ s2l hl2R
  have hDk : (0 : ℝ) < (D : ℝ) ^ (k + 1) := by positivity
  have hDkk : (D : ℝ) ^ (k + 1) ≤ (D : ℝ) ^ (k + 1 + 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hq₂' : 6 * (a : ℝ) / (D : ℝ) ^ (k + 1 + 1) ≤ 6 * a / (D : ℝ) ^ (k + 1) :=
    div_le_div_of_nonneg_left (by positivity) hDk hDkk
  -- (4): $\lVert d\theta\rVert < 12aD^{-(k+1)}$
  have hdθ : |(d : ℝ) * Real.logb 3 2 - ((p₂ - p₁ : ℤ) : ℝ)| < 12 * a / (D : ℝ) ^ (k + 1) := by
    have e : (d : ℝ) * Real.logb 3 2 - ((p₂ - p₁ : ℤ) : ℝ) =
        (((m₁ + d : ℕ) : ℝ) * Real.logb 3 2 - p₂) - ((m₁ : ℝ) * Real.logb 3 2 - p₁) := by
      push_cast; ring
    rw [e]
    calc |(((m₁ + d : ℕ) : ℝ) * Real.logb 3 2 - p₂) - ((m₁ : ℝ) * Real.logb 3 2 - p₁)|
        ≤ |((m₁ + d : ℕ) : ℝ) * Real.logb 3 2 - p₂| + |(m₁ : ℝ) * Real.logb 3 2 - p₁| :=
          abs_sub _ _
      _ < 6 * a / (D : ℝ) ^ (k + 1) + 6 * a / (D : ℝ) ^ (k + 1) := by linarith
      _ = 12 * a / (D : ℝ) ^ (k + 1) := by ring
  have hmat := dio_matveev hM hd1 (p₂ - p₁)
  have hfirst := lt_trans hmat hdθ
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hed : 0 < Real.exp 1 * (d : ℝ) := by
    have := Real.exp_pos 1
    positivity
  have hP0 : 0 < (Real.exp 1 * (d : ℝ)) ^ kappa0 := Real.rpow_pos_of_pos hed _
  have l3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [Real.rpow_neg hed.le, div_lt_div_iff₀ l3p hDk] at hfirst
  have hDlt : (D : ℝ) ^ (k + 1) < 12 * a * Real.log 3 * (Real.exp 1 * (d : ℝ)) ^ kappa0 := by
    calc (D : ℝ) ^ (k + 1) = (Real.exp 1 * (d : ℝ)) ^ kappa0 *
          (((Real.exp 1 * (d : ℝ)) ^ kappa0)⁻¹ * (D : ℝ) ^ (k + 1)) := by field_simp
      _ < (Real.exp 1 * (d : ℝ)) ^ kappa0 * (12 * a * Real.log 3) :=
          mul_lt_mul_of_pos_left hfirst hP0
      _ = 12 * a * Real.log 3 * (Real.exp 1 * (d : ℝ)) ^ kappa0 := by ring
  -- (5): $d < W_a(x)$
  have hA2 := gammaA_thm hM (m₁ + d) hm₂
  have hδ2pos : (0 : ℝ) < delta2 (m₁ + d) := by exact_mod_cast delta2_pos hm₂
  have hδ2x : (delta2 (m₁ + d) : ℝ) ≤ x := by exact_mod_cast hδ₂
  have hm2R : (0 : ℝ) < ((m₁ + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m₁ + d)
  have hem2 : 0 < Real.exp 1 * ((m₁ + d : ℕ) : ℝ) := by
    have := Real.exp_pos 1
    positivity
  have hQ0 : 0 < (Real.exp 1 * ((m₁ + d : ℕ) : ℝ)) ^ kappa0 := Real.rpow_pos_of_pos hem2 _
  rw [div_lt_iff₀ hδ2pos] at hA2
  have hD8 : (8 : ℝ) ≤ (D : ℝ) ^ (k + 1) :=
    le_trans hDR (le_self_pow₀ (by linarith) (by omega))
  have hax : (x : ℝ) < a * (2 : ℝ) ^ m₁ := by nlinarith
  have h2m1 : (0 : ℝ) < (2 : ℝ) ^ m₁ := by positivity
  have h2d : (2 : ℝ) ^ d < 3 * a * (Real.exp 1 * ((m₁ + d : ℕ) : ℝ)) ^ kappa0 := by
    have e : (2 : ℝ) ^ (m₁ + d) = (2 : ℝ) ^ m₁ * (2 : ℝ) ^ d := pow_add _ _ _
    have t1 : (2 : ℝ) ^ m₁ * (2 : ℝ) ^ d <
        3 * (Real.exp 1 * ((m₁ + d : ℕ) : ℝ)) ^ kappa0 * x := by
      rw [← e]
      calc (2 : ℝ) ^ (m₁ + d) < 3 * (Real.exp 1 * ((m₁ + d : ℕ) : ℝ)) ^ kappa0 *
            delta2 (m₁ + d) := hA2
        _ ≤ 3 * (Real.exp 1 * ((m₁ + d : ℕ) : ℝ)) ^ kappa0 * x := by gcongr
    have t2 : 3 * (Real.exp 1 * ((m₁ + d : ℕ) : ℝ)) ^ kappa0 * x <
        3 * (Real.exp 1 * ((m₁ + d : ℕ) : ℝ)) ^ kappa0 * (a * (2 : ℝ) ^ m₁) :=
      mul_lt_mul_of_pos_left hax (by positivity)
    have t3 : (2 : ℝ) ^ m₁ * (2 : ℝ) ^ d <
        (2 : ℝ) ^ m₁ * (3 * a * (Real.exp 1 * ((m₁ + d : ℕ) : ℝ)) ^ kappa0) := by
      calc (2 : ℝ) ^ m₁ * (2 : ℝ) ^ d < 3 * (Real.exp 1 * ((m₁ + d : ℕ) : ℝ)) ^ kappa0 *
            (a * (2 : ℝ) ^ m₁) := lt_trans t1 t2
        _ = (2 : ℝ) ^ m₁ * (3 * a * (Real.exp 1 * ((m₁ + d : ℕ) : ℝ)) ^ kappa0) := by ring
    exact lt_of_mul_lt_mul_left t3 h2m1.le
  have hdlog : (d : ℝ) < Real.logb 2 (3 * a) +
      kappa0 * Real.logb 2 (Real.exp 1 * ((m₁ + d : ℕ) : ℝ)) := by
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h2d
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (ne_of_gt (by linarith : (0 : ℝ) < 3 * a)) (ne_of_gt hQ0),
      Real.logb_rpow_eq_mul_logb_of_pos hem2] at h
    exact h
  have hmM := gamma_m_lt hM hm₂ hδ₂
  have hlogM : Real.logb 2 (Real.exp 1 * ((m₁ + d : ℕ) : ℝ)) <
      Real.logb 2 (Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x))) :=
    Real.logb_lt_logb (by norm_num) hem2 (mul_lt_mul_of_pos_left hmM (Real.exp_pos 1))
  have hdW : (d : ℝ) < Wa a x := by
    unfold Wa
    have := mul_lt_mul_of_pos_left hlogM (by linarith : (0 : ℝ) < kappa0)
    linarith
  -- conclusion: $D^{k+1} < 12a\ln3\,(eW_a(x))^{\kappa_0}$
  have hW1 := UWIDTH3.one_lt_Wa ha x
  have heW : 0 < Real.exp 1 * Wa a x := by
    have := Real.exp_pos 1
    positivity
  have hPW : (Real.exp 1 * (d : ℝ)) ^ kappa0 ≤ (Real.exp 1 * Wa a x) ^ kappa0 :=
    Real.rpow_le_rpow hed.le (mul_le_mul_of_nonneg_left hdW.le (Real.exp_pos 1).le) hk
  have h12 : 0 < 12 * (a : ℝ) * Real.log 3 := by positivity
  have hfin : (D : ℝ) ^ (k + 1) < 12 * a * Real.log 3 * (Real.exp 1 * Wa a x) ^ kappa0 :=
    lt_of_lt_of_le hDlt (mul_le_mul_of_nonneg_left hPW h12.le)
  have hW0 : 0 < (Real.exp 1 * Wa a x) ^ kappa0 := Real.rpow_pos_of_pos heW _
  have h := Real.logb_lt_logb hD1 hDk hfin
  rw [Real.logb_pow, Real.logb_self_eq_one hD1, mul_one,
    Real.logb_mul (ne_of_gt h12) (ne_of_gt hW0), Real.logb_rpow_eq_mul_logb_of_pos heW] at h
  unfold omegaA
  push_cast at h ⊢
  linarith

/-- The end of the lemma of module `U_WIDTH3`: $\omega_a$ is nondecreasing (`Wa_mono`); for $x \ge e^{e^e}$, with $u := \ln x$, $v := \ln u$, $\ell := \ln v \ge 1$,
$\max(m_\dagger, 2\log_2(3x)) \le (m_\dagger + 8)u$, $W_a(x) \le Bv$, and $\log_D(eW_a) \le (\ln(eB) + 1)\ell$. -/
theorem width3_rate_thm : width3_rate_stmt := by
  intro D a hD ha
  have hk1 := one_le_kappa0
  have hk : 0 ≤ kappa0 := by linarith
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (by omega : 1 < D)
  have hDR : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have he2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have l2 : (1 : ℝ) / 2 ≤ Real.log 2 := ChainDio.UDioB.half_le_log_two
  have l3 := UWIDTH3.one_lt_log_three
  constructor
  · intro x x' hxx'
    unfold omegaA
    have hW := UWIDTH3.Wa_mono (a := a) hxx'
    have hW1 := UWIDTH3.one_lt_Wa ha x
    have hlog : Real.logb D (Real.exp 1 * Wa a x) ≤ Real.logb D (Real.exp 1 * Wa a x') :=
      Real.logb_le_logb_of_le hD1 (by positivity) (mul_le_mul_of_nonneg_left hW he.le)
    have := mul_le_mul_of_nonneg_left hlog hk
    linarith
  -- constants
  have hmd1 : (1 : ℝ) ≤ mDagger := by exact_mod_cast UWIDTH3.one_le_mDagger
  set A : ℝ := (mDagger : ℝ) + 8 with hAdef
  have heA : 1 ≤ Real.exp 1 * A :=
    le_trans (by rw [hAdef]; linarith) (le_mul_of_one_le_left (by rw [hAdef]; linarith) he1)
  have hlogeA : 0 ≤ Real.log (Real.exp 1 * A) := Real.log_nonneg heA
  have h3a : Real.logb 2 3 ≤ Real.logb 2 (3 * a) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hl23 := (ChainDio.UDioB.logb_two_three_bounds).1
  set B : ℝ := Real.logb 2 (3 * a) + 2 * kappa0 * (Real.log (Real.exp 1 * A) + 1) with hBdef
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 2 * kappa0 * (Real.log (Real.exp 1 * A) + 1) := by positivity
    rw [hBdef]; linarith
  have heB : 1 ≤ Real.exp 1 * B := le_trans hB1 (le_mul_of_one_le_left (by linarith) he1)
  have hlogeB : 0 ≤ Real.log (Real.exp 1 * B) := Real.log_nonneg heB
  set K0 : ℝ := 1 + Real.logb D (12 * a * Real.log 3) with hK0def
  have hK0 : 0 ≤ K0 := by
    have h12 : (1 : ℝ) ≤ 12 * a * Real.log 3 := by
      have h := mul_le_mul_of_nonneg_left l3.le (by linarith : (0 : ℝ) ≤ 12 * a)
      linarith
    have : 0 ≤ Real.logb D (12 * a * Real.log 3) := Real.logb_nonneg hD1 h12
    rw [hK0def]; linarith
  refine ⟨K0 + kappa0 * (Real.log (Real.exp 1 * B) + 1),
    Real.exp (Real.exp (Real.exp 1)), fun x hX => ?_⟩
  -- $u = \ln x$, $v = \ln u$, $\ell = \ln v$
  have hX0 : 0 < Real.exp (Real.exp (Real.exp 1)) := Real.exp_pos _
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hX0 hX
  have hu : Real.exp (Real.exp 1) ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp (Real.exp 1))]; exact Real.log_le_log hX0 hX
  have hee : Real.exp 1 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr he1
  have hu0 : 0 < Real.log x := by linarith
  have hv : Real.exp 1 ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hu
  have hv0 : 0 < Real.log (Real.log x) := by linarith
  have hℓ : 1 ≤ Real.log (Real.log (Real.log x)) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hv
  -- (a) $M \le Au$
  have hx1 : (1 : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ Real.exp (Real.exp (Real.exp 1)) := Real.one_le_exp (by positivity)
    linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have h3x : Real.log (3 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hx0)]; linarith
  have h3x0 : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have hlb3x : Real.logb 2 (3 * x) ≤ 2 * Real.log (3 * x) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left l2 h3x0
    linarith
  have hMle : max (mDagger : ℝ) (2 * Real.logb 2 (3 * x)) ≤ A * Real.log x := by
    apply max_le
    · have : (mDagger : ℝ) ≤ mDagger * Real.log x :=
        le_mul_of_one_le_right (by linarith) (by linarith)
      rw [hAdef]; linarith
    · have : 0 ≤ (mDagger : ℝ) * Real.log x := mul_nonneg (by linarith) hu0.le
      rw [hAdef]; linarith
  have hM1 := UWIDTH3.one_le_M x
  -- (b) $\log_2(eM) \le 2(\ln(eA) + 1)v$
  have heM : 1 ≤ Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x)) :=
    le_trans hM1 (le_mul_of_one_le_left (by linarith) he1)
  have hleM : 0 ≤ Real.log (Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x))) :=
    Real.log_nonneg heM
  have hlogM : Real.log (Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x))) ≤
      (Real.log (Real.exp 1 * A) + 1) * Real.log (Real.log x) := by
    have h1 : Real.log (Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x))) ≤
        Real.log (Real.exp 1 * A * Real.log x) := by
      apply Real.log_le_log (by linarith)
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hMle he.le
    have h2 := UWIDTH3.log_mul_le heA (le_trans hee hu)
    linarith
  have hlbM : Real.logb 2 (Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x))) ≤
      2 * ((Real.log (Real.exp 1 * A) + 1) * Real.log (Real.log x)) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have hS : 0 ≤ (Real.log (Real.exp 1 * A) + 1) * Real.log (Real.log x) := by positivity
    have := mul_le_mul_of_nonneg_left l2 hS
    linarith
  -- (c) $W_a(x) \le Bv$
  have hlb3a : 0 ≤ Real.logb 2 (3 * a) := by linarith
  have hWle : Wa a x ≤ B * Real.log (Real.log x) := by
    unfold Wa
    have t := mul_le_mul_of_nonneg_left hlbM hk
    have t2 : Real.logb 2 (3 * a) ≤ Real.logb 2 (3 * a) * Real.log (Real.log x) :=
      le_mul_of_one_le_right hlb3a (by linarith)
    rw [hBdef]
    linarith
  -- (d) $\log_D(eW_a) \le (\ln(eB) + 1)\ell$
  have hW1 := UWIDTH3.one_lt_Wa ha x
  have heW : 1 ≤ Real.exp 1 * Wa a x := le_trans hW1.le (le_mul_of_one_le_left (by linarith) he1)
  have hleW : 0 ≤ Real.log (Real.exp 1 * Wa a x) := Real.log_nonneg heW
  have hlD : 1 ≤ Real.log D := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by
      have := UWIDTH3.one_lt_log_three
      have h3 : Real.exp 1 < 3 := by
        rw [← Real.lt_log_iff_exp_lt (by norm_num)]; exact this
      linarith)
  have hlogW : Real.log (Real.exp 1 * Wa a x) ≤
      (Real.log (Real.exp 1 * B) + 1) * Real.log (Real.log (Real.log x)) := by
    have h1 : Real.log (Real.exp 1 * Wa a x) ≤ Real.log (Real.exp 1 * B * Real.log (Real.log x)) := by
      apply Real.log_le_log (by linarith)
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hWle he.le
    have h2 := UWIDTH3.log_mul_le heB hv
    linarith
  have hlbW : Real.logb D (Real.exp 1 * Wa a x) ≤
      (Real.log (Real.exp 1 * B) + 1) * Real.log (Real.log (Real.log x)) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have h0 : 0 ≤ (Real.log (Real.exp 1 * B) + 1) * Real.log (Real.log (Real.log x)) := by
      positivity
    exact le_trans hlogW (le_mul_of_one_le_right h0 hlD)
  -- (e)
  unfold omegaA
  have t := mul_le_mul_of_nonneg_left hlbW hk
  have t2 : K0 ≤ K0 * Real.log (Real.log (Real.log x)) := le_mul_of_one_le_right hK0 hℓ
  linarith

end Collatz.Buchi.R3.F28a
