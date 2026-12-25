/-
The method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`): implementation of the module `U_Basic`.
Written proof: the notation, the first step of the proof of lemma `F28b.step` (the Dirichlet pigeonhole argument),
and the first half of the proof of corollary `F28b.noAbsorb` (edge $1 \to 3$: $\ell = e - 1$; $3 \to 1$: $\ell = e + 2$; $1 \to 1$: $\ell = e + 1$ or $e$).
Existing results used: Mathlib only.
-/
import CollatzProof.Buchi.R3.F28b.Statements
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.DiophantineApproximation.Basic

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

open Collatz.Buchi

universe u v

namespace UBasic

/-- $2^{\vartheta} = 3$. -/
theorem two_rpow_vartheta : (2 : ℝ) ^ vartheta = 3 :=
  Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

/-- $\vartheta > 0$. -/
theorem vartheta_pos : 0 < vartheta := Real.logb_pos (by norm_num) (by norm_num)

/-- $\log_2(2^k) = k$ (natural-number powers). -/
theorem logb_two_pow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = k := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- $\log_2(3^k) = k\vartheta$ (natural-number powers). -/
theorem logb_three_pow (k : ℕ) : Real.logb 2 ((3 : ℝ) ^ k) = k * vartheta := by
  rw [Real.logb_pow]; rfl

/-- For $D \ge 1$, $\log_2D = \lfloor\log_2D\rfloor + \{\log_2D\}$, split into $e$ and $\alpha$. -/
theorem logb_eq_floor_add_fract (x : ℝ) :
    x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm

end UBasic

open UBasic

/-- $\vartheta = \log_2 3$ is irrational ($3^q \ne 2^n$; "$\vartheta$ is irrational" in the written proof). -/
theorem vartheta_irrational : Irrational vartheta := by
  rintro ⟨r, hr⟩
  -- `hr : (r : ℝ) = vartheta`
  have hpos : (0 : ℝ) < r := hr ▸ vartheta_pos
  have hrpos : (0 : ℚ) < r := by exact_mod_cast hpos
  have hnum : 0 < r.num := Rat.num_pos.mpr hrpos
  have hden : 0 < r.den := r.den_pos
  -- $r \cdot \mathrm{den} = \mathrm{num}$
  have hrd : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
    have := Rat.mul_den_eq_num r
    exact_mod_cast this
  -- $2^{\mathrm{num}} = 3^{\mathrm{den}}$ (in the reals)
  have key : (2 : ℝ) ^ ((r.num : ℝ)) = (3 : ℝ) ^ ((r.den : ℝ)) := by
    rw [← hrd, hr, Real.rpow_mul (by norm_num), two_rpow_vartheta]
  rw [Real.rpow_intCast, Real.rpow_natCast] at key
  have hnn : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnum.le
  rw [← hnn, zpow_natCast] at key
  have keyN : (2 : ℕ) ^ r.num.toNat = 3 ^ r.den := by exact_mod_cast key
  have hk : r.num.toNat ≠ 0 := by omega
  have hev : Even ((2 : ℕ) ^ r.num.toNat) := (Nat.even_pow).mpr ⟨even_two, hk⟩
  have hod : Odd ((3 : ℕ) ^ r.den) := Odd.pow (by decide)
  rw [keyN] at hev
  exact (Nat.not_even_iff_odd.mpr hod) hev

/-- $1.58 < \vartheta < 1.59$ ($2^{158} < 3^{100} < 2^{159}$). Used to estimate the sizes of $c_1, c_2$. -/
theorem vartheta_bounds : (158 : ℝ) / 100 < vartheta ∧ vartheta < 159 / 100 := by
  have h3 := logb_three_pow 100
  have h158 := logb_two_pow 158
  have h159 := logb_two_pow 159
  have a1 : Real.logb 2 ((2 : ℝ) ^ 158) < Real.logb 2 ((3 : ℝ) ^ 100) :=
    (Real.logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)).mpr (by norm_num)
  have a2 : Real.logb 2 ((3 : ℝ) ^ 100) < Real.logb 2 ((2 : ℝ) ^ 159) :=
    (Real.logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)).mpr (by norm_num)
  rw [h3, h158] at a1
  rw [h3, h159] at a2
  push_cast at a1 a2
  constructor <;> linarith

/-- $c_1 = \log_2(3/2)$. -/
theorem c1_eq : c1 = Real.logb 2 (3 / 2) := by
  rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  rfl

/-- $0 < c_2 < 1/2 < c_1 < 1$ (as in the written proof). -/
theorem c_bounds : 0 < c2 ∧ c2 < 1 / 2 ∧ 1 / 2 < c1 ∧ c1 < 1 ∧ c1 + c2 = 1 := by
  obtain ⟨h1, h2⟩ := vartheta_bounds
  unfold c1 c2
  refine ⟨by linarith, by linarith, by linarith, by linarith, by ring⟩

/-- $\log_2(1.5D) = \log_2D + c_1$ ($D > 0$). -/
theorem logb_three_halves_mul {D : ℝ} (hD : 0 < D) :
    Real.logb 2 ((3 / 2 : ℝ) * D) = Real.logb 2 D + c1 := by
  rw [Real.logb_mul (by norm_num) hD.ne', c1_eq]
  ring

theorem distZ_nonneg (x : ℝ) : 0 ≤ distZ x := abs_nonneg _

theorem distZ_le_half (x : ℝ) : distZ x ≤ 1 / 2 := abs_sub_round x

/-- $\lVert x\rVert \le \lvert x - n\rvert$ (Mathlib's `round_le`). -/
theorem distZ_le (x : ℝ) (n : ℤ) : distZ x ≤ |x - n| := round_le x n

/-- $\lVert\cdot\rVert$ is invariant under integer translations. -/
theorem distZ_add_int (x : ℝ) (n : ℤ) : distZ (x + n) = distZ x := by
  unfold distZ
  rw [round_add_intCast]
  congr 1
  push_cast
  ring

/-- $\lVert x + y\rVert \le \lVert x\rVert + \lvert y\rvert$. -/
theorem distZ_add_le (x y : ℝ) : distZ (x + y) ≤ distZ x + |y| := by
  unfold distZ
  calc |x + y - (round (x + y) : ℝ)| ≤ |x + y - (round x : ℝ)| := round_le (x + y) (round x)
    _ = |(x - (round x : ℝ)) + y| := by congr 1; ring
    _ ≤ |x - (round x : ℝ)| + |y| := abs_add_le _ _

/-- If $Q \ge 1$, then $\lVert Q\vartheta\rVert > 0$ (irrationality). -/
theorem distZ_pos_mul (Q : ℕ) (hQ : 1 ≤ Q) : 0 < distZ ((Q : ℝ) * vartheta) := by
  have hirr : Irrational ((Q : ℝ) * vartheta) :=
    vartheta_irrational.natCast_mul (by omega)
  unfold distZ
  apply abs_pos.mpr
  exact sub_ne_zero.mpr (hirr.ne_int _)

/-- The Dirichlet pigeonhole argument (the first step of the proof of lemma `F28b.step` in the written proof): if $\pi > 0$, there are $Q \ge 1$ and an integer $n$ with
$0 < \lvert Q\vartheta - n\rvert < \pi$. From Mathlib's `Real.exists_nat_abs_mul_sub_round_le` and irrationality. -/
theorem dirichlet_vartheta (π : ℝ) (hπ : 0 < π) :
    ∃ (Q : ℕ) (n : ℤ), 1 ≤ Q ∧ 0 < |(Q : ℝ) * vartheta - n| ∧ |(Q : ℝ) * vartheta - n| < π := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / π)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  obtain ⟨k, hk0, -, hk⟩ := Real.exists_nat_abs_mul_sub_round_le vartheta hN0
  have hlt : 1 / ((N : ℝ) + 1) < π := by
    have h1 : 1 < (N : ℝ) * π := by
      have := (div_lt_iff₀ hπ).mp hN
      linarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨k, round ((k : ℝ) * vartheta), hk0, distZ_pos_mul k hk0, lt_of_le_of_lt hk hlt⟩

/-- Edge $1 \to 3$: if $\{\log_2D\} \le c_1$ ($\ell = \lfloor\log_2D\rfloor - 1$). Proof of `F28b.noAbsorb` in the written proof; pattern "→3" of the alternating chain. -/
theorem winEdge_one_three {D : ℕ} (hD : 1 ≤ D) (hα : Int.fract (Real.logb 2 (D : ℝ)) ≤ c1) :
    WinEdge D 1 3 := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hsplit := logb_eq_floor_add_fract (Real.logb 2 (D : ℝ))
  have hfr := Int.fract_nonneg (Real.logb 2 (D : ℝ))
  refine ⟨⌊Real.logb 2 (D : ℝ)⌋ - 1, ?_, ?_⟩
  · simp only [Nat.cast_ofNat, Nat.cast_one, div_one]
    change Real.logb 2 (D : ℝ) ≤ vartheta + _
    push_cast
    unfold c1 at hα
    linarith
  · rw [logb_three_halves_mul hDpos]
    simp only [Nat.cast_ofNat, Nat.cast_one, div_one]
    change vartheta + _ ≤ _
    push_cast
    unfold c1
    linarith

/-- Edge $3 \to 1$: if $\{\log_2D\} \le c_2$ ($\ell = \lfloor\log_2D\rfloor + 2$). The pattern "→1". -/
theorem winEdge_three_one {D : ℕ} (hD : 1 ≤ D) (hα : Int.fract (Real.logb 2 (D : ℝ)) ≤ c2) :
    WinEdge D 3 1 := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hsplit := logb_eq_floor_add_fract (Real.logb 2 (D : ℝ))
  have hfr := Int.fract_nonneg (Real.logb 2 (D : ℝ))
  obtain ⟨-, -, hc1, -, -⟩ := c_bounds
  have hinv : Real.logb 2 ((1 : ℝ) / 3) = -vartheta := by
    rw [one_div, Real.logb_inv]; rfl
  refine ⟨⌊Real.logb 2 (D : ℝ)⌋ + 2, ?_, ?_⟩
  · simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [hinv]
    push_cast
    unfold c2 at hα
    linarith
  · simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [hinv, logb_three_halves_mul hDpos]
    push_cast
    unfold c1 at hc1 ⊢
    linarith

/-- Self-loop $1 \to 1$: if $\{\log_2D\} \ge c_2$ ($\ell = \lfloor\log_2D\rfloor + 1$) or $\{\log_2D\} = 0$ ($\ell = \lfloor\log_2D\rfloor$). Pattern "same". -/
theorem winEdge_one_one {D : ℕ} (hD : 1 ≤ D)
    (hα : c2 ≤ Int.fract (Real.logb 2 (D : ℝ)) ∨ Int.fract (Real.logb 2 (D : ℝ)) = 0) :
    WinEdge D 1 1 := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hsplit := logb_eq_floor_add_fract (Real.logb 2 (D : ℝ))
  have hfr := Int.fract_nonneg (Real.logb 2 (D : ℝ))
  have hfr1 := Int.fract_lt_one (Real.logb 2 (D : ℝ))
  obtain ⟨-, -, hc1, -, hsum⟩ := c_bounds
  have h0 : Real.logb 2 (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 0 := by simp
  rcases hα with hα | hα
  · refine ⟨⌊Real.logb 2 (D : ℝ)⌋ + 1, ?_, ?_⟩
    · rw [h0]; push_cast; linarith
    · rw [h0, logb_three_halves_mul hDpos]; push_cast; linarith
  · refine ⟨⌊Real.logb 2 (D : ℝ)⌋, ?_, ?_⟩
    · rw [h0]; linarith
    · rw [h0, logb_three_halves_mul hDpos]; linarith

/-- An edge depends only on the ratio (the first sentence of the proof of corollary `F28b.noAbsorb` in the written proof). -/
theorem winEdge_mul {D c lam lam' : ℕ} (hc : 0 < c) (hl : 0 < lam) :
    WinEdge D (c * lam) (c * lam') ↔ WinEdge D lam lam' := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hratio : ((c * lam' : ℕ) : ℝ) / ((c * lam : ℕ) : ℝ) = (lam' : ℝ) / (lam : ℝ) := by
    push_cast
    exact mul_div_mul_left _ _ hc'
  unfold WinEdge
  rw [hratio]

end Collatz.Buchi.R3.F28b
