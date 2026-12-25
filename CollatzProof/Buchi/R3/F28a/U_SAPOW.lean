/-
Implementation of module `U_SAPOW` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: lemma `F28a.win_stmt`, lemma `F28a.saPow_stmt`, and the example ($A = \{a\}$) in the written proof, and the family corollary of `F28a.saPow_stmt`
($a$ replaced by a positive real $\lambda$).
- `F28a.win_stmt`: the lower bound is the definition of `FirstLong` itself; the upper bound $2y' + 2 \le 3D(y+1)$ is `firstLong_win` of the base ($D \ge 1$ suffices).
- `F28a.saPow_stmt`: it is shown that the ratio $a'2^{m'}/(a2^m) = (a'/a)2^{m'-m}$ of a witness $a2^m$ of $y \in S_A$ and a witness $a'2^{m'}$ of $y' \in S_A$ lies in $W$
  (as in the written proof's proof: the lower end from $a2^m \le (1+\varepsilon)y$ and $a'2^{m'} \ge (1-\varepsilon)y' \ge (1-\varepsilon)Dy$; the upper end from $a2^m \ge (1-\varepsilon)y$,
  $a'2^{m'} \le (1+\varepsilon)y'$, and $y' < 1.5D(y+1) \le 1.5D(1 + 1/y_0)y$). $y_0 \ge 1$ is used for $y > 0$ and $1/y \le 1/y_0$.
- Example: with $\varepsilon \le 0.01$, $y_0 \ge 100$, and $D = 9\cdot2^s$, $W \subseteq (2^{s+3}, 2^{s+4})$ (the lower end from $(1-\varepsilon)/(1+\varepsilon)\cdot9 > 8$, which follows from
  $\varepsilon < 1/17$; the upper end from $13.5(1+\varepsilon)(1 + 1/y_0) \le 13.5\cdot1.0201 < 16 \cdot 0.99 \le 16(1-\varepsilon)$).
  The ratio in $(\dagger_{\{\lambda\}})$ is $\lambda/\lambda = 1$, so if $2^j \in W$, then $s + 3 < j < s + 4$, which is impossible for an integer.
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.TransCh.U_ChainB

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

theorem win_thm : win_stmt := by
  intro D hD y y' h
  refine ⟨?_, firstLong_win (by omega) h⟩
  obtain ⟨j, rfl, hj, -⟩ := h
  exact hj

namespace USAPOW

/-- Rewriting the ratio: $(a'/a)2^{m'-m} = a'2^{m'}/(a2^m)$ (both sides are 0 even when $a = 0$). -/
theorem ratio_eq (a a' : ℝ) (m m' : ℕ) :
    a' / a * (2 : ℝ) ^ ((m' : ℤ) - (m : ℤ)) = (a' * (2 : ℝ) ^ m') / (a * (2 : ℝ) ^ m) := by
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, div_mul_div_comm]

/-- The body of the proof of `F28a.saPow_stmt`: the ratio of two witnesses lies in $W$. -/
theorem ratio_mem {D : ℕ} {ε y0 : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hy0 : 1 ≤ y0)
    {y y' : ℕ} {a a' : ℝ} {m m' : ℕ} (ha : 0 < a) (hyy0 : y0 ≤ (y : ℝ))
    (hy : |(y : ℝ) - a * (2 : ℝ) ^ m| ≤ ε * y) (hy' : |(y' : ℝ) - a' * (2 : ℝ) ^ m'| ≤ ε * y')
    (hlo : D * (y + 1) ≤ y') (hhi : 2 * y' + 2 ≤ 3 * D * (y + 1)) :
    a' / a * (2 : ℝ) ^ ((m' : ℤ) - (m : ℤ)) ∈ winW D ε y0 := by
  rw [ratio_eq]
  set P : ℝ := a * (2 : ℝ) ^ m with hPdef
  set P' : ℝ := a' * (2 : ℝ) ^ m' with hP'def
  have hP : 0 < P := mul_pos ha (by positivity)
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  obtain ⟨hy1', hy2'⟩ := abs_le.mp hy'
  have hlo' : (D : ℝ) * ((y : ℝ) + 1) ≤ (y' : ℝ) := by exact_mod_cast hlo
  have hhi' : 2 * (y' : ℝ) + 2 ≤ 3 * (D : ℝ) * ((y : ℝ) + 1) := by exact_mod_cast hhi
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hypos : (0 : ℝ) < y := by linarith
  have h1e : 0 < 1 - ε := by linarith
  have h1e' : 0 < 1 + ε := by linarith
  refine ⟨?_, ?_⟩
  · -- lower end: $(1-\varepsilon)DP \le (1+\varepsilon)P'$
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h1e' hP]
    have hPle : P ≤ (1 + ε) * y := by linarith
    have hP'ge : (1 - ε) * y' ≤ P' := by linarith
    have hDy : (D : ℝ) * y ≤ y' := by nlinarith
    calc (1 - ε) * D * P ≤ (1 - ε) * D * ((1 + ε) * y) :=
          mul_le_mul_of_nonneg_left hPle (mul_nonneg h1e.le hD0)
      _ = (1 + ε) * (1 - ε) * (D * y) := by ring
      _ ≤ (1 + ε) * (1 - ε) * y' := mul_le_mul_of_nonneg_left hDy (mul_nonneg h1e'.le h1e.le)
      _ = (1 + ε) * ((1 - ε) * y') := by ring
      _ ≤ (1 + ε) * P' := mul_le_mul_of_nonneg_left hP'ge h1e'.le
      _ = P' * (1 + ε) := by ring
  · -- upper end: $(1-\varepsilon)P' \le (1+\varepsilon)QP$, $Q := 1.5D(1 + 1/y_0)$
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hP h1e]
    set Q : ℝ := 3 / 2 * D * (1 + 1 / y0) with hQdef
    have hy0pos : 0 < y0 := by linarith
    have hQ0 : 0 ≤ Q := by positivity
    have hratio : 1 ≤ (y : ℝ) / y0 := (one_le_div hy0pos).mpr hyy0
    have hQy : (y' : ℝ) ≤ Q * y := by
      have e : Q * y = 3 / 2 * D * (y + y / y0) := by
        rw [hQdef]; field_simp
      rw [e]
      have : 3 / 2 * (D : ℝ) * ((y : ℝ) + 1) ≤ 3 / 2 * D * (y + y / y0) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hP'le : P' ≤ (1 + ε) * y' := by linarith
    have hPge : (1 - ε) * y ≤ P := by linarith
    calc P' * (1 - ε) ≤ (1 + ε) * y' * (1 - ε) := mul_le_mul_of_nonneg_right hP'le h1e.le
      _ = (1 + ε) * (1 - ε) * y' := by ring
      _ ≤ (1 + ε) * (1 - ε) * (Q * y) := mul_le_mul_of_nonneg_left hQy (mul_nonneg h1e'.le h1e.le)
      _ = (1 + ε) * Q * ((1 - ε) * y) := by ring
      _ ≤ (1 + ε) * Q * P := mul_le_mul_of_nonneg_left hPge (mul_nonneg h1e'.le hQ0)

end USAPOW

open USAPOW

theorem saPow_thm : saPow_stmt := by
  intro D hD ε y0 hε0 hε1 hy0 A hA hdag y y' hy hfl hy'
  obtain ⟨hyy0, a, haA, m, hm⟩ := hy
  obtain ⟨-, a', ha'A, m', hm'⟩ := hy'
  obtain ⟨hlo, hhi⟩ := win_thm D hD y y' hfl
  exact hdag a haA a' ha'A ((m' : ℤ) - m)
    (ratio_mem hε0 hε1 hy0 (hA a haA) hyy0 hm hm' hlo hhi)

theorem saPowEx_thm : saPowEx_stmt := by
  intro s lam ε y0 hlam hε0 hε1 hy0 a ha a' ha' j hmem
  rw [Finset.mem_singleton] at ha ha'
  subst ha ha'
  rw [div_self hlam.ne', one_mul] at hmem
  obtain ⟨hlo, hhi⟩ := hmem
  have hD : (((9 * 2 ^ s : ℕ) : ℕ) : ℝ) = 9 * (2 : ℝ) ^ s := by push_cast; ring
  rw [hD] at hlo hhi
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have h1e' : 0 < 1 + ε := by linarith
  have h1e : 0 < 1 - ε := by linarith
  have hL : 8 * (2 : ℝ) ^ s < (1 - ε) / (1 + ε) * (9 * 2 ^ s) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ h1e']
    nlinarith [mul_pos h2s (show (0 : ℝ) < 1 - 17 * ε by linarith)]
  have hU : (1 + ε) / (1 - ε) * (3 / 2 * (9 * 2 ^ s) * (1 + 1 / y0)) < 16 * (2 : ℝ) ^ s := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ h1e]
    have hu0 : 0 < 1 / y0 := by positivity
    have hu : 1 / y0 ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hy0
    have hprod : ε * (1 / y0) ≤ 1 / 100 * (1 / 100) :=
      mul_le_mul hε1 hu hu0.le (by norm_num)
    have key : 27 / 2 * ((1 + ε) * (1 + 1 / y0)) < 16 * (1 - ε) := by nlinarith
    have := mul_lt_mul_of_pos_left key h2s
    nlinarith
  have e3 : (2 : ℝ) ^ ((s : ℤ) + 3) = 8 * 2 ^ s := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; norm_num; ring
  have e4 : (2 : ℝ) ^ ((s : ℤ) + 4) = 16 * 2 ^ s := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; norm_num; ring
  have h1 : (2 : ℝ) ^ ((s : ℤ) + 3) < 2 ^ j := by rw [e3]; linarith
  have h2 : (2 : ℝ) ^ j < 2 ^ ((s : ℤ) + 4) := by rw [e4]; linarith
  rw [zpow_lt_zpow_iff_right₀ one_lt_two] at h1 h2
  omega

end Collatz.Buchi.R3.F28a
