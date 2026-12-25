/-
Implementation of module `U_Mat23` of the base theorem `TransCh.transCh` and the mirror lemmas.
Written proof: the transcription of Matveev (2000), Corollary 2.3, Lemma `F28a.gamma*_stmt`, and the setting of the mirror lemmas. The proof
of `matveev23` applies the transcription with ($K = \mathbb Q$, $\sigma$ = `Rat.castHom ℝ`, $\iota$ = `Fin 2`,
`jn = 1`, $\alpha = (2, 3)$, $b = (u, v)$, $A = (\ln2, \ln3)$). The hypothesis `σ (α j) ≠ 1` added to the transcription
(the original's "nonzero values of the logarithms" on p. 1219) is supplied by `norm_num` as $2 \ne 1$, $3 \ne 1$.
-/
import CollatzProof.Buchi.R3.TransCh.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.TransCh

open Collatz.Buchi

namespace UMat23

/-- $\ln 2 \ge 1/2$ ($1 - 1/2 \le \ln2$). -/
theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

/-- $C_1(2, 1) \ge 4$: both terms of the min are at least 4 (the first is at least $30^5$, the second is $2^{32}$). -/
theorem four_le_matveevC1_two : (4 : ℝ) ≤ matveevC1 2 1 := by
  unfold matveevC1
  have he : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hr : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ (3.5 : ℝ) := by
    apply Real.one_le_rpow <;> norm_num
  have h1 : (Real.exp 1 * ((2 : ℕ) : ℝ) / 2) ^ (1 : ℝ) = Real.exp 1 := by
    rw [Real.rpow_one]; push_cast; ring
  rw [h1, inv_one, one_mul]
  apply le_min
  · have h30 : (4 : ℝ) ≤ (30 : ℝ) ^ (2 + 3) := by norm_num
    have hp : (0 : ℝ) ≤ (30 : ℝ) ^ (2 + 3) := by positivity
    calc (4 : ℝ) ≤ (30 : ℝ) ^ (2 + 3) := h30
      _ = 1 * (30 : ℝ) ^ (2 + 3) * 1 := by ring
      _ ≤ Real.exp 1 * (30 : ℝ) ^ (2 + 3) * ((2 : ℕ) : ℝ) ^ (3.5 : ℝ) := by
          gcongr
  · norm_num

end UMat23

theorem matveevC1_two_pos : 0 < matveevC1 2 1 := by
  unfold matveevC1; positivity

theorem one_le_kappa0 : 1 ≤ kappa0 := by
  unfold kappa0
  have h4 := UMat23.four_le_matveevC1_two
  have l2 := UMat23.half_le_log_two
  have l3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hA : (0 : ℝ) ≤ matveevC1 2 1 := by linarith
  calc (1 : ℝ) = 4 * (1 / 2) * (1 / 2) := by norm_num
    _ ≤ matveevC1 2 1 * Real.log 2 * Real.log 3 := by
        gcongr
        linarith

theorem matveev23 : matveev23_stmt := by
  intro hM u v hΛ B hB hu hv
  have l2 : (1 : ℝ) / 2 ≤ Real.log 2 := UMat23.half_le_log_two
  have l3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have l3p : 0 < Real.log 3 := by linarith
  have hsum : (∑ j : Fin 2, ((![u, v] : Fin 2 → ℤ) j : ℝ) *
      Real.log ((Rat.castHom ℝ) ((![2, 3] : Fin 2 → ℚ) j))) =
      (u : ℝ) * Real.log 2 + (v : ℝ) * Real.log 3 := by
    simp [Fin.sum_univ_two]
  have h := hM ℚ (Rat.castHom ℝ) (ι := Fin 2) 1 ![2, 3] ![u, v] ![Real.log 2, Real.log 3]
    (by simp) (by intro j; fin_cases j <;> simp)
    (by intro j; fin_cases j <;> norm_num)
    (by
      intro j
      fin_cases j
      · refine ⟨?_, ?_, ?_⟩
        · have := Rat.logHeight₁_natCast 2; simp at this ⊢; rw [this]
        · simp [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
        · simp; linarith
      · refine ⟨?_, ?_, ?_⟩
        · have := Rat.logHeight₁_natCast 3; simp at this ⊢; rw [this]
        · simp [abs_of_pos l3p]
        · simp; linarith)
    (by rw [hsum]; exact hΛ) B hB
    (by
      intro j
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [div_le_iff₀ l3p]
        have h0 : 0 ≤ |(u : ℝ)| := abs_nonneg _
        nlinarith
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [mul_div_assoc, div_self (ne_of_gt l3p), mul_one]; exact hv)
  rw [hsum] at h
  simpa [kappa0, Fin.prod_univ_two, Module.finrank_self, mul_comm, mul_left_comm, mul_assoc] using h

end Collatz.Buchi.R3.TransCh
