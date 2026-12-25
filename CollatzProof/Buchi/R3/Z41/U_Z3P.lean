/-
Implementation of the module `U_Z3P` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).
Proves `fm_small`, `z41_3p`.
`fm_small` applies the upstream `firstMoment_le_gf` (module `U_FM`) with $z = 51/50$, $\beta = 1$, $w = 41/100$
(with $\beta = 1$ the leading factor is 1; $Z_j \le z$ follows from $2w + w^2 z \le 1$; $(1/z)^k \le e^{-0.018k}$ from $1/z \le 1 - 0.018$).
`z41_3p` bounds $k \le 0.1n$ by `fm_small`, $k \in [0.1n, 0.2n]$ by `cells_mid` (module `U_CELLS`, $d \ge 10$), and
$d < 10$ by the trivial upper bound $P_d(k) \le 2^{1024}$ ($c := 0.018\delta$).
-/
import CollatzProof.Buchi.R3.Z41.Statements
import CollatzProof.Buchi.R3.Z41.U_GF
import CollatzProof.Buchi.R3.Z41.U_FM
import CollatzProof.Buchi.R3.Z41.U_CELLS

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

namespace UZ3P

/-- $e^{-9/10} \le 41/100$: $e^{9/10} = (e^{9/40})^4 \ge (1 + 9/40 + (9/40)^2/2)^4 \ge 100/41$. -/
theorem exp_neg_nine_tenths_le : Real.exp (-(9 / 10)) ≤ 41 / 100 := by
  have h1 : 1 + 9 / 40 + (9 / 40 : ℝ) ^ 2 / 2 ≤ Real.exp (9 / 40) :=
    Real.quadratic_le_exp_of_nonneg (by norm_num)
  have h2 : Real.exp (9 / 10) = Real.exp (9 / 40) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : (100 / 41 : ℝ) ≤ Real.exp (9 / 10) := by
    rw [h2]
    calc (100 / 41 : ℝ) ≤ (1 + 9 / 40 + (9 / 40 : ℝ) ^ 2 / 2) ^ 4 := by norm_num
      _ ≤ Real.exp (9 / 40) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  rw [Real.exp_neg, ← one_div]
  calc 1 / Real.exp (9 / 10) ≤ 1 / (100 / 41 : ℝ) := one_div_le_one_div_of_le (by norm_num) h3
    _ = 41 / 100 := by norm_num

/-- For $w = 41/100$, $z = 51/50$, $Z_j \le z$ ($(1 + wz)^2 - 1 \le z$; $Z_j \ge 0$ is `zit_nonneg`). -/
theorem zit_le_fix (j : ℕ) : Zit (41 / 100) (51 / 50) j ≤ 51 / 50 := by
  induction j with
  | zero => exact le_of_eq rfl
  | succ j ih =>
    have h0 := zit_nonneg (41 / 100 : ℝ) (51 / 50) (by norm_num) (by norm_num) j
    have hs : Zit (41 / 100 : ℝ) (51 / 50) (j + 1) = (1 + 41 / 100 * Zit (41 / 100) (51 / 50) j) ^ 2 - 1 := rfl
    rw [hs]
    have hp : (1 + 41 / 100 * Zit (41 / 100 : ℝ) (51 / 50) j) ^ 2 ≤ (1 + 41 / 100 * (51 / 50 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hq : (1 + 41 / 100 * (51 / 50 : ℝ)) ^ 2 - 1 ≤ 51 / 50 := by norm_num
    linarith

/-- A trivial upper bound for small $d$ (the same proof as the auxiliary lemma of the module `U_CELLS`; auxiliary lemmas cannot be used across modules, so it is copied). -/
theorem fm_le_triv (d k : ℕ) (hd : d + 1 ≤ 10) : firstMoment d k ≤ (2 : ℝ) ^ 1024 := by
  unfold firstMoment
  have hterm : ∀ K ∈ (oddH d).powersetCard k,
      (1 - ((clos d K).card : ℝ) / (2 : ℝ) ^ (d + 1)) ^ (2 ^ (d + 1) - 2 * k) ≤ 1 := by
    intro K _
    have hc : ((clos d K).card : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
      have h := Finset.card_le_univ (clos d K)
      rw [Fintype.card_fin] at h
      exact_mod_cast h
    have hq : ((clos d K).card : ℝ) / (2 : ℝ) ^ (d + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hc
    have hq0 : 0 ≤ ((clos d K).card : ℝ) / (2 : ℝ) ^ (d + 1) := by positivity
    exact pow_le_one₀ (by linarith) (by linarith)
  have hodd : (oddH d).card ≤ 2 ^ (d + 1) := by
    have h := Finset.card_le_univ (oddH d)
    rwa [Fintype.card_fin] at h
  calc ∑ K ∈ (oddH d).powersetCard k,
        (1 - ((clos d K).card : ℝ) / (2 : ℝ) ^ (d + 1)) ^ (2 ^ (d + 1) - 2 * k)
      ≤ ∑ K ∈ (oddH d).powersetCard k, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = (((oddH d).card.choose k : ℕ) : ℝ) := by simp
    _ ≤ (((2 ^ (oddH d).card : ℕ)) : ℝ) := by exact_mod_cast Nat.choose_le_two_pow _ _
    _ = (2 : ℝ) ^ (oddH d).card := by push_cast; ring
    _ ≤ (2 : ℝ) ^ (2 ^ (d + 1)) := pow_le_pow_right₀ (by norm_num) hodd
    _ ≤ (2 : ℝ) ^ 1024 := by
        apply pow_le_pow_right₀ (by norm_num)
        calc 2 ^ (d + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hd
          _ = 1024 := by norm_num

end UZ3P

/-- $k \le 0.1n$: with $w = 0.414 < \sqrt2 - 1$ and $z = 1$, $Z_j \le 1$ and $P_d(k) \le 2e^{-0.018k}$.
(The implementation applies `firstMoment_le_gf` with $w = 0.41$, $z = 1.02$, $\beta = 1$.) -/
theorem fm_small : ∀ d k : ℕ, (k : ℝ) ≤ (1 / 10 : ℝ) * (2 : ℝ) ^ d →
    firstMoment d k ≤ 2 * Real.exp (-(0.018 * k)) := by
  intro d k hk
  have hn : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hk2 : 2 * k ≤ 2 ^ (d + 1) := by
    have h1 : (k : ℝ) ≤ (2 : ℝ) ^ d := by linarith
    have h2 : k ≤ 2 ^ d := by exact_mod_cast h1
    rw [pow_succ]; omega
  have hw : Real.exp (-(1 * (1 - (k : ℝ) / (2 : ℝ) ^ d))) ≤ 41 / 100 := by
    have h1 : (k : ℝ) / (2 : ℝ) ^ d ≤ 1 / 10 := by rw [div_le_iff₀ hn]; linarith
    calc Real.exp (-(1 * (1 - (k : ℝ) / (2 : ℝ) ^ d))) ≤ Real.exp (-(9 / 10)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ 41 / 100 := UZ3P.exp_neg_nine_tenths_le
  have h := firstMoment_le_gf d k hk2 (51 / 50) 1 (41 / 100) (by norm_num) le_rfl (by norm_num)
    (by norm_num) hw
  have e1 : Real.exp (((2 : ℝ) ^ (d + 1) - 2 * k) * (1 - 1 - Real.log 1)) = 1 := by
    rw [Real.log_one]; simp
  rw [e1, one_mul] at h
  have hZ := UZ3P.zit_le_fix d
  have hZ0 := zit_nonneg (41 / 100 : ℝ) (51 / 50) (by norm_num) (by norm_num) d
  have hpow : (1 / (51 / 50 : ℝ)) ^ k ≤ Real.exp (-(0.018 * k)) := by
    have hb : 1 / (51 / 50 : ℝ) ≤ Real.exp (-0.018) := by
      have h3 := Real.add_one_le_exp (-0.018)
      have h4 : 1 / (51 / 50 : ℝ) ≤ -0.018 + 1 := by norm_num
      linarith
    have e2 : Real.exp (-(0.018 * (k : ℝ))) = Real.exp (-0.018) ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e2]
    exact pow_le_pow_left₀ (by norm_num) hb k
  have hfac0 : 0 ≤ 1 + 41 / 100 * Zit (41 / 100 : ℝ) (51 / 50) d := by
    have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 41 / 100) hZ0; linarith
  have hfac : 1 + 41 / 100 * Zit (41 / 100 : ℝ) (51 / 50) d ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hZ (by norm_num : (0 : ℝ) ≤ 41 / 100); linarith
  calc firstMoment d k ≤ (1 / (51 / 50 : ℝ)) ^ k * (1 + 41 / 100 * Zit (41 / 100) (51 / 50) d) := h
    _ ≤ Real.exp (-(0.018 * k)) * 2 := mul_le_mul hpow hfac hfac0 (Real.exp_pos _).le
    _ = 2 * Real.exp (-(0.018 * k)) := mul_comm _ _

/-- **Corollary `Z41.z41_3p`** (`z41_3p_stmt`). $c := 0.018\delta$, $C := 2^{1024}e^{1024c} + 2$. -/
theorem z41_3p : z41_3p_stmt := by
  intro δ hδ hδ1
  refine ⟨(2 : ℝ) ^ 1024 * Real.exp (0.018 * δ * 1024) + 2, 0.018 * δ, by positivity, ?_⟩
  intro d k h1 h2
  have hn : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hE := Real.exp_pos (-(0.018 * δ * (2 : ℝ) ^ d))
  have hA : (0 : ℝ) ≤ (2 : ℝ) ^ 1024 * Real.exp (0.018 * δ * 1024) := by positivity
  by_cases hk : (k : ℝ) ≤ (1 / 10 : ℝ) * (2 : ℝ) ^ d
  · have h := fm_small d k hk
    have hc : Real.exp (-(0.018 * (k : ℝ))) ≤ Real.exp (-(0.018 * δ * (2 : ℝ) ^ d)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc firstMoment d k ≤ 2 * Real.exp (-(0.018 * (k : ℝ))) := h
      _ ≤ 2 * Real.exp (-(0.018 * δ * (2 : ℝ) ^ d)) := mul_le_mul_of_nonneg_left hc (by norm_num)
      _ ≤ ((2 : ℝ) ^ 1024 * Real.exp (0.018 * δ * 1024) + 2) * Real.exp (-(0.018 * δ * (2 : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hE.le
  · have hk' : (1 / 10 : ℝ) * (2 : ℝ) ^ d ≤ k := (not_le.mp hk).le
    by_cases hd : 10 ≤ d
    · have h := cells_mid d k hd hk' h2
      have hcd : 0.018 * δ * (2 : ℝ) ^ d ≤ 0.05 * (2 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right (by linarith) hn.le
      have hc : Real.exp (-(0.05 * (2 : ℝ) ^ d)) ≤ Real.exp (-(0.018 * δ * (2 : ℝ) ^ d)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hC : (1 : ℝ) ≤ (2 : ℝ) ^ 1024 * Real.exp (0.018 * δ * 1024) + 2 :=
        le_trans (by norm_num) (le_add_of_nonneg_left hA)
      calc firstMoment d k ≤ Real.exp (-(0.05 * (2 : ℝ) ^ d)) := h
        _ ≤ Real.exp (-(0.018 * δ * (2 : ℝ) ^ d)) := hc
        _ ≤ ((2 : ℝ) ^ 1024 * Real.exp (0.018 * δ * 1024) + 2) * Real.exp (-(0.018 * δ * (2 : ℝ) ^ d)) :=
            le_mul_of_one_le_left hE.le hC
    · have hd' : d + 1 ≤ 10 := by omega
      have h2d : (2 : ℝ) ^ d ≤ 1024 := by
        have h3 : 2 ^ d ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ 10 := by exact_mod_cast h3
        have h5 : (2 : ℝ) ^ 10 = 1024 := by norm_num
        linarith
      have hcd : 0.018 * δ * (2 : ℝ) ^ d ≤ 0.018 * δ * 1024 :=
        mul_le_mul_of_nonneg_left h2d (by positivity)
      have hc : Real.exp (-(0.018 * δ * 1024)) ≤ Real.exp (-(0.018 * δ * (2 : ℝ) ^ d)) :=
        Real.exp_le_exp.mpr (by linarith)
      have e1 : (2 : ℝ) ^ 1024 * Real.exp (0.018 * δ * 1024) * Real.exp (-(0.018 * δ * 1024)) =
          (2 : ℝ) ^ 1024 := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      calc firstMoment d k ≤ (2 : ℝ) ^ 1024 := UZ3P.fm_le_triv d k hd'
        _ = (2 : ℝ) ^ 1024 * Real.exp (0.018 * δ * 1024) * Real.exp (-(0.018 * δ * 1024)) := e1.symm
        _ ≤ (2 : ℝ) ^ 1024 * Real.exp (0.018 * δ * 1024) * Real.exp (-(0.018 * δ * (2 : ℝ) ^ d)) :=
            mul_le_mul_of_nonneg_left hc hA
        _ ≤ ((2 : ℝ) ^ 1024 * Real.exp (0.018 * δ * 1024) + 2) * Real.exp (-(0.018 * δ * (2 : ℝ) ^ d)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hE.le

end Collatz.Buchi.R3.Z41
