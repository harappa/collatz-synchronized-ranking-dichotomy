import CollatzProof.Buchi.R3.Q5UB.U_SPECa

/-!
# Implementation of the module `U_SPECb` of `R3/Q5UB`

$\log_2\rho(P) = \inf_{n\ge1} n^{-1}\log_2 Z_n$ (`spec_growth_stmt`).

Route of the proof: (i) from submultiplicativity, $Z_{kn} \le Z_n^k$ ($k \ge 1$), hence $Z_{kn}^{1/(kn)} \le Z_n^{1/n}$. The left side converges to
$\rho$ as $k \to \infty$ (a subsequence), so $\rho \le Z_n^{1/n}$ (for every $n \ge 1$). If $Z_n = 0$ then $\rho = 0$. This gives
$\log_2\rho \le \inf$. (ii) If $\log_2\rho < c$, then $\rho < 2^c$, and by the convergence $Z_n^{1/n} < 2^c$ for large $n$,
hence $n^{-1}\log_2 Z_n < c$ ($-\infty$ if $Z_n = 0$). Fekete's lemma is not used.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal Topology

namespace USPECb

/-- $Z_{kn} \le Z_n^k$ ($k \ge 1$, nonnegative matrices). -/
theorem zsum_mul_le {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (n : ℕ) :
    ∀ k : ℕ, 1 ≤ k → Zsum P (k * n) ≤ Zsum P n ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    calc Zsum P ((k + 1) * n) = Zsum P (k * n + n) := by rw [Nat.succ_mul]
      _ ≤ Zsum P (k * n) * Zsum P n := zsum_submul P hP (k * n) n
      _ ≤ Zsum P n ^ k * Zsum P n :=
          mul_le_mul_of_nonneg_right ih (zsum_nonneg P hP n)
      _ = Zsum P n ^ (k + 1) := (pow_succ _ _).symm

/-- $\rho(P) \le Z_n^{1/n}$ ($n \ge 1$, nonnegative matrices). -/
theorem rho_le_root {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (n : ℕ) (hn : 1 ≤ n) :
    rhoR P ≤ (ENNReal.ofReal (Zsum P n)) ^ (1 / (n : ℝ)) := by
  have hT := zsum_root_tendsto P hP
  have hmul : Filter.Tendsto (fun k : ℕ => k * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun a b hab => Nat.mul_le_mul_right n hab)
      (fun b => ⟨b, Nat.le_mul_of_pos_right b hn⟩)
  refine le_of_tendsto (hT.comp hmul) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  simp only [Function.comp_apply]
  have hZn : 0 ≤ Zsum P n := zsum_nonneg P hP n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  calc (ENNReal.ofReal (Zsum P (k * n))) ^ (1 / ((k * n : ℕ) : ℝ))
      ≤ (ENNReal.ofReal (Zsum P n ^ k)) ^ (1 / ((k * n : ℕ) : ℝ)) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (zsum_mul_le P hP n k hk))
          (by positivity)
    _ = (ENNReal.ofReal (Zsum P n)) ^ (1 / (n : ℝ)) := by
        rw [ENNReal.ofReal_pow hZn, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        push_cast
        field_simp

/-- $\log_2\rho(P) \le n^{-1}\log_2 Z_n$ ($n \ge 1$). -/
theorem lg2E_le_lgRate {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (n : ℕ) (hn : 1 ≤ n) :
    lg2E (rhoR P) ≤ lgRate (Zsum P n) n := by
  have hρ := rho_le_root P hP n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  unfold lgRate
  by_cases hpos : 0 < Zsum P n
  · rw [ite_eq_left hpos]
    rw [ENNReal.ofReal_rpow_of_nonneg hpos.le hp.le] at hρ
    unfold lg2E
    split_ifs with h0 htop
    · exact bot_le
    · exact absurd (htop ▸ hρ) (by simp)
    · rw [EReal.coe_le_coe_iff]
      have hle : (rhoR P).toReal ≤ Zsum P n ^ (1 / (n : ℝ)) :=
        ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hpos.le _) hρ
      have hpos' : 0 < (rhoR P).toReal := ENNReal.toReal_pos h0 htop
      calc Real.logb 2 (rhoR P).toReal ≤ Real.logb 2 (Zsum P n ^ (1 / (n : ℝ))) :=
            (Real.logb_le_logb one_lt_two hpos' (Real.rpow_pos_of_pos hpos _)).mpr hle
        _ = Real.logb 2 (Zsum P n) / n := by
            rw [Real.logb_rpow_eq_mul_logb_of_pos hpos]
            ring
  · rw [ite_eq_right hpos]
    have hZ0 : Zsum P n = 0 := le_antisymm (not_lt.mp hpos) (zsum_nonneg P hP n)
    rw [hZ0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp] at hρ
    have h0 : rhoR P = 0 := le_antisymm hρ bot_le
    unfold lg2E
    rw [ite_eq_left h0]

/-- $\inf_{n\ge1} n^{-1}\log_2 Z_n \le c$ (when $\log_2\rho(P) < c$). -/
theorem growth_le_of_lt {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (c : ℝ) (hc : lg2E (rhoR P) < (c : EReal)) :
    growth P ≤ (c : EReal) := by
  have h2c : (0 : ℝ) < (2 : ℝ) ^ c := Real.rpow_pos_of_pos two_pos c
  have hlt : rhoR P < ENNReal.ofReal ((2 : ℝ) ^ c) := by
    unfold lg2E at hc
    split_ifs at hc with h0 htop
    · rw [h0]
      exact ENNReal.ofReal_pos.mpr h2c
    · exact absurd hc (not_lt.mpr le_top)
    · rw [EReal.coe_lt_coe_iff] at hc
      have hpos' : 0 < (rhoR P).toReal := ENNReal.toReal_pos h0 htop
      have hlt' : (rhoR P).toReal < (2 : ℝ) ^ c :=
        (Real.logb_lt_iff_lt_rpow one_lt_two hpos').mp hc
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff h2c).mpr hlt'
  have hT := zsum_root_tendsto P hP
  obtain ⟨n, hn1, hnlt⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hT.eventually (gt_mem_nhds hlt))).exists
  refine (iInf₂_le n hn1 : growth P ≤ lgRate (Zsum P n) n).trans ?_
  unfold lgRate
  by_cases hpos : 0 < Zsum P n
  · rw [ite_eq_left hpos, EReal.coe_le_coe_iff]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hp : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hpos.le hp] at hnlt
    have hlt2 : Zsum P n ^ (1 / (n : ℝ)) < (2 : ℝ) ^ c :=
      ((ENNReal.ofReal_lt_ofReal_iff' ).mp hnlt).1
    have hlog : Real.logb 2 (Zsum P n ^ (1 / (n : ℝ))) < c :=
      (Real.logb_lt_iff_lt_rpow one_lt_two (Real.rpow_pos_of_pos hpos _)).mpr hlt2
    rw [Real.logb_rpow_eq_mul_logb_of_pos hpos] at hlog
    have : Real.logb 2 (Zsum P n) / n = 1 / (n : ℝ) * Real.logb 2 (Zsum P n) := by ring
    rw [this]
    exact hlog.le
  · rw [ite_eq_right hpos]
    exact bot_le

end USPECb

open USPECb in
theorem spec_growth : spec_growth_stmt := by
  intro ι _ _ P hP
  apply le_antisymm
  · exact le_iInf₂ fun n hn => lg2E_le_lgRate P hP n hn
  · exact EReal.le_of_forall_lt_iff_le.mp fun c hc => growth_le_of_lt P hP c hc

end Collatz.Buchi.R3.Q5UB
