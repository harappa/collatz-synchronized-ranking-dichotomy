/-
Implementation of the module `U_K2a` of `SRUp` and `SRUp.rho*_eq`.
The shared definitions are in `Defs.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Defs
import CollatzProof.Buchi.R3.SRUp.U_MM
import CollatzProof.Buchi.R3.SRUp.U_CD

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## U_K2a -/

theorem two_pow_le_hatN (m : ℕ) (hm : 1 ≤ m) : 2 ^ m ≤ hatN m := by
  unfold hatN
  have h : 1 ≤ 2 * m * (m + 1) ^ 3 := by
    have : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc 2 ^ m = 1 * 2 ^ m := by ring
    _ ≤ 2 * m * (m + 1) ^ 3 * 2 ^ m := Nat.mul_le_mul_right _ h

theorem hatN_succ_le (m : ℕ) : hatN (m + 1) ≤ 2 * (m + 2) ^ 4 * 2 ^ (m + 1) := by
  unfold hatN
  have h : 2 * (m + 1) * (m + 1 + 1) ^ 3 ≤ 2 * (m + 2) ^ 4 := by
    have : (m + 1 + 1) ^ 3 = (m + 2) ^ 3 := rfl
    rw [this, pow_succ (m + 2) 3]
    nlinarith [Nat.zero_le ((m + 2) ^ 3)]
  exact Nat.mul_le_mul_right _ h

namespace UK2

theorem hatN_mono {a b : ℕ} (h : a ≤ b) : hatN a ≤ hatN b := by
  unfold hatN
  have h1 : 2 * a ≤ 2 * b := by omega
  have h2 : (a + 1) ^ 3 ≤ (b + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

theorem lt_hatN (k : ℕ) (hk : 1 ≤ k) : k < hatN k :=
  lt_of_lt_of_le (Nat.lt_two_pow_self) (two_pow_le_hatN k hk)

end UK2

/-- If $N \ge \widehat N_{m_1}$, a window exists. -/
theorem pick_window (m1 N : ℕ) (hm1 : 1 ≤ m1) (hN : hatN m1 ≤ N) :
    ∃ m, m1 ≤ m ∧ hatN m ≤ N ∧ N < hatN (m + 1) := by
  classical
  have hm1N : m1 ≤ N := (UK2.lt_hatN m1 hm1).le.trans hN
  refine ⟨Nat.findGreatest (fun m' => hatN m' ≤ N) N, Nat.le_findGreatest hm1N hN,
    Nat.findGreatest_spec (P := fun m' => hatN m' ≤ N) hm1N hN, ?_⟩
  by_contra hcon0
  have hcon := not_lt.1 hcon0
  have hle : Nat.findGreatest (fun m' => hatN m' ≤ N) N + 1 ≤ N :=
    (UK2.lt_hatN _ (by omega)).le.trans hcon
  exact Nat.findGreatest_is_greatest (P := fun m' => hatN m' ≤ N) (Nat.lt_succ_self _) hle hcon

/-- With $\delta$ and $D$ fixed, $N_m \le \widehat N_m$ from some $m_1$ on. -/
theorem sr_window (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < Real.log (4 / 3)) (D : ℕ) :
    ∃ m1 : ℕ, 1 ≤ m1 ∧ ∀ m, m1 ≤ m → srBound m (srH m δ D) ≤ hatN m := by
  set q : ℝ := (3 / 2 : ℝ) * Real.exp δ with hq
  have hq0 : 0 < q := by positivity
  have hq2 : q / 2 < 1 := by
    have : Real.exp δ < 4 / 3 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]; exact Real.exp_lt_exp.2 hδ'
    rw [hq]; linarith
  have t1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := q / 2)
    (by rw [abs_of_pos (by positivity)]; exact hq2)
  have t2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := (1 / 2 : ℝ)) (by norm_num)
  have e1 := t1.eventually_le_const (u := 1 / (81 * (D : ℝ) + 2)) (by positivity)
  have e2 := t2.eventually_le_const (u := 1 / 162) (by norm_num)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (e1.and e2)
  refine ⟨max M 1, le_max_right _ _, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨h1, h2⟩ := hM m (le_trans (le_max_left _ _) hm)
  apply (sr_bound_le m _).trans
  unfold srBoundCoarse hatN
  -- move to the reals
  have hV : (srV m : ℝ) ≤ ((m : ℝ) + 2) ^ 2 / 2 := by
    have hdiv : srV m * 2 ≤ (m + 1) * (m + 2) := by unfold srV; exact Nat.div_mul_le_self _ _
    have : ((srV m : ℕ) : ℝ) * 2 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by exact_mod_cast hdiv
    nlinarith
  have hH := sr_H_le m δ D hδ
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h81 : ((m : ℝ) + 2) ^ 4 ≤ 81 * (m : ℝ) ^ 4 := by
    have : (m : ℝ) + 2 ≤ 3 * m := by linarith
    have h0 : 0 ≤ (m : ℝ) + 2 := by positivity
    calc ((m : ℝ) + 2) ^ 4 ≤ (3 * (m : ℝ)) ^ 4 := pow_le_pow_left₀ h0 this 4
      _ = 81 * (m : ℝ) ^ 4 := by ring
  have hpow : (q / 2) ^ m * (2 : ℝ) ^ m = q ^ m := by rw [← mul_pow]; congr 1; ring
  have hpow2 : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have key : ((srV m : ℕ) : ℝ) ^ 2 * (2 * (srH m δ D : ℝ) + 2) ≤ (2 : ℝ) ^ m := by
    have hV2 : ((srV m : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) + 2) ^ 4 / 4 := by
      have h0 : (0 : ℝ) ≤ (srV m : ℝ) := by positivity
      calc ((srV m : ℕ) : ℝ) ^ 2 ≤ (((m : ℝ) + 2) ^ 2 / 2) ^ 2 := pow_le_pow_left₀ h0 hV 2
        _ = ((m : ℝ) + 2) ^ 4 / 4 := by ring
    have hH2 : 2 * (srH m δ D : ℝ) + 2 ≤ 2 * (D : ℝ) * q ^ m + 4 := by rw [hq]; linarith
    have hD0 : (0 : ℝ) ≤ D := by positivity
    have hqm : 0 ≤ q ^ m := by positivity
    have hm4 : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
    -- h1 : m^4 (q/2)^m ≤ 1/(81D+2), h2 : m^4 (1/2)^m ≤ 1/162
    have h1' : (m : ℝ) ^ 4 * q ^ m * (81 * (D : ℝ) + 2) ≤ 2 ^ m := by
      have := h1
      rw [le_div_iff₀ (by positivity)] at this
      calc (m : ℝ) ^ 4 * q ^ m * (81 * (D : ℝ) + 2)
          = ((m : ℝ) ^ 4 * (q / 2) ^ m * (81 * (D : ℝ) + 2)) * 2 ^ m := by rw [← hpow]; ring
        _ ≤ 1 * 2 ^ m := by apply mul_le_mul_of_nonneg_right this h2m.le
        _ = 2 ^ m := one_mul _
    have h2' : (m : ℝ) ^ 4 * 162 ≤ 2 ^ m := by
      have := h2
      rw [le_div_iff₀ (by norm_num)] at this
      calc (m : ℝ) ^ 4 * 162 = ((m : ℝ) ^ 4 * (1 / 2) ^ m * 162) * 2 ^ m := by
            rw [show ((m : ℝ) ^ 4 * (1 / 2) ^ m * 162) * 2 ^ m = (m : ℝ) ^ 4 * 162 * ((1 / 2) ^ m * 2 ^ m) by ring,
              hpow2, mul_one]
        _ ≤ 1 * 2 ^ m := by apply mul_le_mul_of_nonneg_right this h2m.le
        _ = 2 ^ m := one_mul _
    calc ((srV m : ℕ) : ℝ) ^ 2 * (2 * (srH m δ D : ℝ) + 2)
        ≤ ((m : ℝ) + 2) ^ 4 / 4 * (2 * (D : ℝ) * q ^ m + 4) := by
          apply mul_le_mul hV2 hH2 (by positivity) (by positivity)
      _ ≤ 81 * (m : ℝ) ^ 4 / 4 * (2 * (D : ℝ) * q ^ m + 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ ≤ 2 ^ m := by nlinarith
  have keyN : srV m ^ 2 * (2 * srH m δ D + 2) ≤ 2 ^ m := by
    have : ((srV m ^ 2 * (2 * srH m δ D + 2) : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by push_cast; exact key
    exact_mod_cast this
  have hbig : 2 ^ m ≤ m * (m + 1) ^ 3 * 2 ^ m := by
    have : 1 ≤ m * (m + 1) ^ 3 := by
      have : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    calc 2 ^ m = 1 * 2 ^ m := by ring
      _ ≤ m * (m + 1) ^ 3 * 2 ^ m := Nat.mul_le_mul_right _ this
  have : m * (m + 1) ^ 3 * 2 ^ m + srV m ^ 2 * (2 * srH m δ D + 2) ≤ 2 * m * (m + 1) ^ 3 * 2 ^ m := by
    nlinarith
  exact this

end Collatz.Buchi.R3.SRUp
