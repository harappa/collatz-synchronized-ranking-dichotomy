/-
Module `U_U7n` of H5 (no `sorry`). **Optional** (a remark of the written proof).
Uses the upstream modules `U_U2` (`kn_le`), `U_U5c` (`cnt`), `U_U6` (`optB`), `U_U7` (`choose_le_exp_entropy`,
`exp_entropy_le_choose`, `kn_real`). Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H5.U7n`.
-/
import CollatzProof.Buchi.R3.H5.U_U2
import CollatzProof.Buchi.R3.H5.U_U5c
import CollatzProof.Buchi.R3.H5.U_U6
import CollatzProof.Buchi.R3.H5.U_U7

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

namespace U7n

open Real

/-- $\rho := 1/\log_23 = \ln 2/\ln 3$. -/
noncomputable def rhoR : ℝ := Real.log 2 / Real.log 3

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

/-- $3/5 \le \rho$ ($3^3 \le 2^5$). -/
lemma rho_ge : (3 : ℝ) / 5 ≤ rhoR := by
  rw [rhoR, le_div_iff₀ log3_pos]
  have h : Real.log ((3 : ℝ) ^ 3) ≤ Real.log ((2 : ℝ) ^ 5) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- $\rho \le 2/3$ ($2^3 \le 3^2$). -/
lemma rho_le : rhoR ≤ 2 / 3 := by
  rw [rhoR, div_le_iff₀ log3_pos]
  have h : Real.log ((2 : ℝ) ^ 3) ≤ Real.log ((3 : ℝ) ^ 2) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

lemma hEnt_mul : hEnt * Real.log 2 = Real.binEntropy rhoR := by
  rw [hEnt, rhoR, div_mul_cancel₀ _ log2_pos.ne']

lemma exp_nat_log {x : ℝ} (hx : 0 < x) (m : ℕ) : Real.exp (m * Real.log x) = x ^ m := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

lemma mem_Icc_of {x : ℝ} (h1 : (1 : ℝ) / 2 ≤ x) (h2 : x ≤ 1) : x ∈ Set.Icc (2⁻¹ : ℝ) 1 :=
  ⟨by rw [← one_div]; exact h1, h2⟩

/-- $\rho \in [1/2, 1]$. -/
lemma rho_mem : rhoR ∈ Set.Icc (2⁻¹ : ℝ) 1 :=
  mem_Icc_of (by linarith [rho_ge]) (by linarith [rho_le])

/-- $k^n - k^{n-1} \ge k^n/2$ ($k \ge 2$, $n \ge 1$). -/
lemma sub_pow_ge {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (k : ℝ) ^ n / 2 ≤ (k : ℝ) ^ n - (k : ℝ) ^ (n - 1) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have e : (k : ℝ) ^ n = (k : ℝ) ^ (n - 1) * k := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have h0 : 0 ≤ (k : ℝ) ^ (n - 1) := by positivity
  rw [e]; nlinarith

/-- $\binom n{k_n-1} \le 4\binom n{k_n}$ ($n \ge 200$). -/
lemma choose_pred_le (n : ℕ) (hn : 200 ≤ n) :
    n.choose (kn n - 1) ≤ 4 * n.choose (kn n) := by
  have hr := kn_real n
  have hρ1 := rho_ge
  have hρ2 := rho_le
  have hnR : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : 1 ≤ kn n := by
    have : (0 : ℝ) < kn n := by
      have : (0 : ℝ) < n * (Real.log 2 / Real.log 3) := by
        rw [← rhoR]; nlinarith
      linarith [hr.1]
    exact_mod_cast this
  have h3 : 3 * kn n ≤ 2 * n + 2 := by
    have : (3 * kn n : ℝ) < 2 * n + 3 := by
      have := hr.2; rw [← rhoR] at this; nlinarith
    have : (3 * kn n : ℕ) < 2 * n + 3 := by exact_mod_cast this
    omega
  have e := Nat.choose_succ_right_eq n (kn n - 1)
  rw [Nat.sub_add_cancel hk1] at e
  have hpos : 0 < n - (kn n - 1) := by omega
  have h4 : n.choose (kn n - 1) * (n - (kn n - 1)) ≤ 4 * n.choose (kn n) * (n - (kn n - 1)) := by
    rw [← e]
    calc n.choose (kn n) * kn n ≤ n.choose (kn n) * (4 * (n - (kn n - 1))) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 4 * n.choose (kn n) * (n - (kn n - 1)) := by ring
  exact Nat.le_of_mul_le_mul_right h4 hpos

end U7n

open U7n in
/-- Upper side of the remark (from (b)). -/
theorem noteFracUpper : noteFracUpper_stmt := by
  intro k hk hev
  refine ⟨5, fun B n hn => ?_⟩
  obtain ⟨q, hq⟩ := hev
  have hb := optB k hk ⟨q, hq⟩ B n hn
  have hk2 : k / 2 = q := by omega
  rw [hk2] at hb
  have hq1 : 1 ≤ q := by omega
  have hr := kn_real n
  have hnR : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  -- $\binom n{k_n} \le e^{nH(\rho)}$
  set H := Real.binEntropy rhoR with hH
  have hxmem : ((kn n : ℝ) / n) ∈ Set.Icc (2⁻¹ : ℝ) 1 := by
    have h1 : rhoR ≤ (kn n : ℝ) / n := by
      rw [le_div_iff₀ hnpos, mul_comm]; exact hr.1
    have h2 : (kn n : ℝ) ≤ n := by exact_mod_cast kn_le n
    exact mem_Icc_of (by linarith [rho_ge]) (by rw [div_le_one hnpos]; exact h2)
  have hle : rhoR ≤ (kn n : ℝ) / n := by
    rw [le_div_iff₀ hnpos, mul_comm]; exact hr.1
  have hHx : Real.binEntropy ((kn n : ℝ) / n) ≤ H :=
    Real.binEntropy_strictAntiOn.antitoneOn rho_mem hxmem hle
  have hC : (n.choose (kn n) : ℝ) ≤ Real.exp (n * H) :=
    (choose_le_exp_entropy n (kn n) (kn_le n)).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hHx hnpos.le))
  -- the form of the right-hand side
  have h2 : (2 : ℝ) ^ (-(1 - hEnt) * n + 5) = Real.exp (n * H) / 2 ^ n * 32 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have e1 : Real.log 2 * (-(1 - hEnt) * n + 5) =
        (n * H + (5 : ℕ) * Real.log 2) - n * Real.log 2 := by
      rw [hH, ← hEnt_mul]; push_cast; ring
    rw [e1, Real.exp_sub, Real.exp_add, exp_nat_log (by norm_num), exp_nat_log (by norm_num)]
    ring
  rw [h2]
  set E := Real.exp (n * H) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set Q : ℝ := (q : ℝ) ^ n with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ (by exact_mod_cast hq1)
  have hkn : (k : ℝ) ^ n = 2 ^ n * Q := by
    rw [hQ, hq]; push_cast; rw [← mul_pow]; ring
  have hsub := sub_pow_ge hk (by omega : 1 ≤ n)
  have hP : (0 : ℝ) < 2 ^ n := by positivity
  have hbR : (FCount k B (· < ·) n : ℝ) ≤ 5 * (Q + 1) * n.choose (kn n) := by
    rw [hQ]; exact_mod_cast hb
  calc (FCount k B (· < ·) n : ℝ) ≤ 5 * (Q + 1) * n.choose (kn n) := hbR
    _ ≤ 5 * (Q + 1) * E := mul_le_mul_of_nonneg_left hC (by positivity)
    _ ≤ 16 * E * Q := by nlinarith
    _ = E / 2 ^ n * 32 * ((k : ℝ) ^ n / 2) := by rw [hkn]; field_simp; ring
    _ ≤ E / 2 ^ n * 32 * ((k : ℝ) ^ n - (k : ℝ) ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)

open U7n in
/-- Lower side of the remark (from `H5.cnt`). -/
theorem noteFracLower : noteFracLower_stmt.{u} := by
  intro τ _ k hk hev R N hN htr hwf B
  obtain ⟨C, d, T0, hT⟩ := cnt hk hev hN htr hwf B
  refine ⟨C, ((d + 3 : ℕ) : ℝ), T0 + 200, fun Ts hTs => ?_⟩
  obtain ⟨n, h1, h2, h3⟩ := hT Ts (by omega)
  refine ⟨n, h1, h2, ?_⟩
  have hn : 200 ≤ n := by omega
  obtain ⟨q, hq⟩ := hev
  have hk2 : k / 2 = q := by omega
  rw [hk2] at h3
  have hr := kn_real n
  have hnR : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hρ1 := rho_ge
  have hρ2 := rho_le
  set H := Real.binEntropy rhoR with hH
  -- $x := (k_n - 1)/n \in [1/2, \rho]$
  have hk1 : 1 ≤ kn n := by
    have : (0 : ℝ) < kn n := by
      have : (0 : ℝ) < n * (Real.log 2 / Real.log 3) := by rw [← rhoR]; nlinarith
      linarith [hr.1]
    exact_mod_cast this
  have hcast : ((kn n - 1 : ℕ) : ℝ) = (kn n : ℝ) - 1 := by
    rw [Nat.cast_sub hk1]; norm_num
  have hxle : ((kn n - 1 : ℕ) : ℝ) / n ≤ rhoR := by
    rw [div_le_iff₀ hnpos, hcast]; have := hr.2; rw [← rhoR] at this; linarith
  have hxmem : ((kn n - 1 : ℕ) : ℝ) / n ∈ Set.Icc (2⁻¹ : ℝ) 1 := by
    refine mem_Icc_of ?_ (hxle.trans (by linarith [rho_le]))
    rw [le_div_iff₀ hnpos, hcast]
    have := hr.1; rw [← rhoR] at this; nlinarith
  have hHx : H ≤ Real.binEntropy (((kn n - 1 : ℕ) : ℝ) / n) :=
    Real.binEntropy_strictAntiOn.antitoneOn hxmem rho_mem hxle
  have hknle : kn n - 1 ≤ n := by have := kn_le n; omega
  have hE1 := exp_entropy_le_choose n (kn n - 1) hknle
  have hratio : (n.choose (kn n - 1) : ℝ) ≤ 4 * n.choose (kn n) := by
    exact_mod_cast choose_pred_le n hn
  -- $e^{nH(\rho)} \le 4(n+1)\binom n{k_n}$
  have hEb : Real.exp (n * H) ≤ 4 * (n + 1) * n.choose (kn n) := by
    calc Real.exp (n * H) ≤ Real.exp (n * Real.binEntropy (((kn n - 1 : ℕ) : ℝ) / n)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hHx hnpos.le)
      _ ≤ (n + 1) * (n.choose (kn n - 1) : ℝ) := hE1
      _ ≤ (n + 1) * (4 * n.choose (kn n)) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 4 * (n + 1) * n.choose (kn n) := by ring
  -- the form of the left-hand side
  have h2' : (2 : ℝ) ^ (-(1 - hEnt) * n - ((d + 3 : ℕ) : ℝ) * Real.logb 2 n) =
      Real.exp (n * H) / 2 ^ n / (n : ℝ) ^ (d + 3) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have e1 : Real.log 2 * (-(1 - hEnt) * n - ((d + 3 : ℕ) : ℝ) * Real.logb 2 n) =
        n * H - n * Real.log 2 - ((d + 3 : ℕ) : ℝ) * Real.log n := by
      rw [hH, ← hEnt_mul, ← Real.log_div_log]
      field_simp [log2_pos.ne']
      ring
    rw [e1, Real.exp_sub, Real.exp_sub, exp_nat_log (by norm_num), exp_nat_log hnpos]
  rw [h2']
  set E := Real.exp (n * H) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set Q : ℝ := (q : ℝ) ^ n with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hkn : (k : ℝ) ^ n = 2 ^ n * Q := by
    rw [hQ, hq]; push_cast; rw [← mul_pow]; ring
  have hsub : (k : ℝ) ^ n - (k : ℝ) ^ (n - 1) ≤ (k : ℝ) ^ n := by
    have : (0 : ℝ) ≤ (k : ℝ) ^ (n - 1) := by positivity
    linarith
  have h3R : Q * n.choose (kn n) ≤ (n : ℝ) ^ d * FCount k B R n := by
    rw [hQ]; exact_mod_cast h3
  have hP : (0 : ℝ) < 2 ^ n := by positivity
  have hnd : (0 : ℝ) < (n : ℝ) ^ (d + 3) := by positivity
  have hn3 : 4 * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 3 := by
    have hsq : (200 : ℝ) * 200 ≤ n * n := mul_le_mul hnR hnR (by norm_num) hnpos.le
    have : (200 : ℝ) * 200 * n ≤ n * n * n := mul_le_mul_of_nonneg_right hsq hnpos.le
    rw [pow_three]; nlinarith
  have hF0 : (0 : ℝ) ≤ FCount k B R n := by positivity
  calc E / 2 ^ n / (n : ℝ) ^ (d + 3) * ((k : ℝ) ^ n - (k : ℝ) ^ (n - 1))
      ≤ E / 2 ^ n / (n : ℝ) ^ (d + 3) * (2 ^ n * Q) := by
        rw [← hkn]; exact mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = E * Q / (n : ℝ) ^ (d + 3) := by field_simp
    _ ≤ (4 * (n + 1) * n.choose (kn n)) * Q / (n : ℝ) ^ (d + 3) := by
        gcongr
    _ = 4 * (n + 1) * (Q * n.choose (kn n)) / (n : ℝ) ^ (d + 3) := by ring
    _ ≤ 4 * (n + 1) * ((n : ℝ) ^ d * FCount k B R n) / (n : ℝ) ^ (d + 3) := by
        gcongr
    _ ≤ (n : ℝ) ^ 3 * ((n : ℝ) ^ d * FCount k B R n) / (n : ℝ) ^ (d + 3) := by
        gcongr
    _ = FCount k B R n := by
        rw [pow_add]; field_simp

end Collatz.Buchi.R3.H5
