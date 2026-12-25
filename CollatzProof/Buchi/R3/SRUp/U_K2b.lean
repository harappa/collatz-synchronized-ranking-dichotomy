/-
Implementation of the module `U_K2b` of `SRUp` and `SRUp.rho*_eq`.
The shared definitions are in `Defs.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Defs
import CollatzProof.Buchi.R3.SRUp.U_K2a
import CollatzProof.Buchi.R3.SRUp.U_CH
import CollatzProof.Buchi.R3.SRUp.U_RH

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## U_K2b -/

namespace UK2

/-- Polynomials lose to exponentials: if $b > 1$, then $2(m+2)^4 \le b^m$ from some $M$ on. -/
theorem poly_le_exp (b : ℝ) (hb : 1 < b) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 2 * ((m : ℝ) + 2) ^ 4 ≤ b ^ m := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt 4 hb
  have e := t.eventually_le_const (u := 1 / 162) (by norm_num)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 e
  refine ⟨max M 1, fun m hm => ?_⟩
  have h := hM m (le_trans (le_max_left _ _) hm)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_right _ _) hm
  have hbm : 0 < b ^ m := by positivity
  rw [div_le_iff₀ hbm] at h
  have h81 : ((m : ℝ) + 2) ^ 4 ≤ 81 * (m : ℝ) ^ 4 := by
    have : (m : ℝ) + 2 ≤ 3 * m := by linarith
    calc ((m : ℝ) + 2) ^ 4 ≤ (3 * (m : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
      _ = 81 * (m : ℝ) ^ 4 := by ring
  nlinarith

end UK2

/-- Assembly of the first claim. -/
theorem assembly1 (c : ℕ → ℝ) (hc : WindowBound c) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < Real.log (4 / 3) / 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → c N ≤ (N : ℝ) ^ (-(Real.logb 2 (1 / rhoDelta δ)) + ε) := by
  have hl43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  set D : ℕ := ⌈1 / δ⌉₊ with hDdef
  have hD : 1 / δ ≤ (D : ℝ) := Nat.le_ceil _
  obtain ⟨m1, hm1, hwin⟩ := sr_window δ hδ.le (by linarith) D
  obtain ⟨hρ0, -, hρ1⟩ := rho_delta δ hδ.le
  have hρ1' := hρ1 hδ'
  set ρ := rhoDelta δ with hρ
  set γ := Real.logb 2 (1 / ρ) with hγ
  have hγ0 : 0 < γ := Real.logb_pos (by norm_num) (by rw [one_lt_div hρ0]; exact hρ1')
  have hργ : ρ = (2 : ℝ) ^ (-γ) := by
    rw [Real.rpow_neg (by norm_num), hγ, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    field_simp
  obtain ⟨M, hM⟩ := UK2.poly_le_exp ((2 : ℝ) ^ (ε / γ)) (Real.one_lt_rpow (by norm_num) (by positivity))
  refine ⟨hatN (max m1 (max M 1)), fun N hN => ?_⟩
  obtain ⟨m, hmge, hmN, hNm⟩ := pick_window (max m1 (max M 1)) N (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hm1' : m1 ≤ m := le_trans (le_max_left _ _) hmge
  have hM' : M ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmge
  have hmpos : 1 ≤ m := le_trans hm1 hm1'
  have hcN := hc N m δ D hmpos hδ hδ' hD ((hwin m hm1').trans hmN)
  have htail := (sr_tail (m + 1) δ hδ.le).1
  have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast] at htail
  have h1 : c N ≤ ρ ^ (m + 1) := hcN.trans htail
  -- ρ^(m+1) = (2^(m+1))^(-γ)
  have h2 : ρ ^ (m + 1) = ((2 : ℝ) ^ (m + 1)) ^ (-γ) := by
    rw [hργ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans (Nat.one_le_two_pow.trans (two_pow_le_hatN m hmpos)) hmN
    exact_mod_cast this
  -- N < 2(m+2)^4 2^(m+1)
  have h3 : (N : ℝ) < 2 * ((m : ℝ) + 2) ^ 4 * (2 : ℝ) ^ (m + 1) := by
    have := lt_of_lt_of_le hNm (hatN_succ_le m)
    exact_mod_cast this
  have hP : (0 : ℝ) < 2 * ((m : ℝ) + 2) ^ 4 := by positivity
  have h4 : (N : ℝ) / (2 * ((m : ℝ) + 2) ^ 4) < (2 : ℝ) ^ (m + 1) := by
    rw [div_lt_iff₀ hP]; linarith
  have h5 : ((2 : ℝ) ^ (m + 1)) ^ (-γ) ≤ ((N : ℝ) / (2 * ((m : ℝ) + 2) ^ 4)) ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h4.le (by linarith)
  have h6 : ((N : ℝ) / (2 * ((m : ℝ) + 2) ^ 4)) ^ (-γ) = (N : ℝ) ^ (-γ) * (2 * ((m : ℝ) + 2) ^ 4) ^ γ := by
    rw [Real.div_rpow hNpos.le hP.le, Real.rpow_neg hP.le]
    field_simp
  -- (2(m+2)^4)^γ ≤ 2^(mε) ≤ N^ε
  have h7 : (2 * ((m : ℝ) + 2) ^ 4) ^ γ ≤ (N : ℝ) ^ ε := by
    have hpoly := hM m hM'
    have e1 : ((2 : ℝ) ^ (ε / γ)) ^ m = ((2 : ℝ) ^ m) ^ (ε / γ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [e1] at hpoly
    have hpoly' := Real.rpow_le_rpow hP.le hpoly hγ0.le
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hγ0.ne'] at hpoly'
    have h2m : ((2 : ℝ) ^ m) ≤ N := by
      have := (two_pow_le_hatN m hmpos).trans hmN
      exact_mod_cast this
    exact hpoly'.trans (Real.rpow_le_rpow (by positivity) h2m hε.le)
  calc c N ≤ ρ ^ (m + 1) := h1
    _ = ((2 : ℝ) ^ (m + 1)) ^ (-γ) := h2
    _ ≤ ((N : ℝ) / (2 * ((m : ℝ) + 2) ^ 4)) ^ (-γ) := h5
    _ = (N : ℝ) ^ (-γ) * (2 * ((m : ℝ) + 2) ^ 4) ^ γ := h6
    _ ≤ (N : ℝ) ^ (-γ) * (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = (N : ℝ) ^ (-γ + ε) := by rw [Real.rpow_add hNpos]

/-- Assembly of the second claim. -/
theorem assembly2 (c : ℕ → ℝ) (hc : WindowBound c) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → c N ≤ (N : ℝ) ^ (-cT + ε) := by
  have hl43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlam : 0 < lam0 := by
    unfold lam0
    apply Real.logb_pos (by norm_num)
    rw [one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  set δ : ℝ := min (Real.log (4 / 3) / 4) (ε * Real.log 2 / (2 * lam0)) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ < Real.log (4 / 3) / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ2 : δ ≤ ε * Real.log 2 / (2 * lam0) := min_le_right _ _
  obtain ⟨N0, hN0⟩ := assembly1 c hc δ hδ0 hδ1 (ε / 2) (by positivity)
  obtain ⟨hρ0, hρle, -⟩ := rho_delta δ hδ0.le
  -- γ ≥ c - λ0 δ/ln 2 ≥ c - ε/2
  have hγ : cT - ε / 2 ≤ Real.logb 2 (1 / rhoDelta δ) := by
    have h1 : (2 : ℝ) ^ (cT - lam0 * δ / Real.log 2) ≤ 1 / rhoDelta δ := by
      rw [le_div_iff₀ hρ0]
      calc (2 : ℝ) ^ (cT - lam0 * δ / Real.log 2) * rhoDelta δ
          ≤ (2 : ℝ) ^ (cT - lam0 * δ / Real.log 2) * ((2 : ℝ) ^ (-cT) * Real.exp (lam0 * δ)) :=
            mul_le_mul_of_nonneg_left hρle (by positivity)
        _ = 1 := by
          have he : Real.exp (lam0 * δ) = (2 : ℝ) ^ (lam0 * δ / Real.log 2) := by
            rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; field_simp
          rw [he, ← mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          ring_nf; simp
    have h2 := (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2 h1
    have h3 : lam0 * δ / Real.log 2 ≤ ε / 2 := by
      rw [div_le_iff₀ hl2]
      have := mul_le_mul_of_nonneg_left hδ2 hlam.le
      calc lam0 * δ ≤ lam0 * (ε * Real.log 2 / (2 * lam0)) := this
        _ = ε / 2 * Real.log 2 := by field_simp
    linarith
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  apply (hN0 N (le_trans (le_max_left _ _) hN)).trans
  apply Real.rpow_le_rpow_of_exponent_le hN1
  linarith

end Collatz.Buchi.R3.SRUp
