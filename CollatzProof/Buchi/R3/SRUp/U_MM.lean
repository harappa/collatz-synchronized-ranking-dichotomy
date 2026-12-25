/-
Implementation of the module `U_MM` of `SRUp` and `SRUp.rho*_eq`.
The shared definitions are in `Defs.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Defs
import CollatzProof.Buchi.R3.SRUp.U_TR
import CollatzProof.Buchi.R3.SRUp.U_MS
import CollatzProof.Buchi.R3.SRUp.U_CD
import CollatzProof.Buchi.R3.LexMax.U_B4a
import CollatzProof.Buchi.R3.LexMax.U_B4b

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## U_MM -/

theorem sr_order : sr_order_stmt := by
  intro m δ D
  refine ⟨fun x y z h1 h2 => lt_trans h1 h2, fun x => lt_irrefl _, ?_⟩
  exact InvImage.wf (PhiSR m δ D) wellFounded_lt

theorem sr_machine : sr_machine_stmt := by
  intro m δ D hm
  obtain ⟨M, hM⟩ := sr_val_SRState m δ D hm
  exact ⟨SRState m δ D, inferInstance, M, card_SRState_le m δ D, pad_of_val _ M hM⟩

theorem sr_inO : sr_inO_stmt := by
  intro m δ D hm
  obtain ⟨M, hM⟩ := sr_val_SRState m δ D hm
  obtain ⟨htr, -, hwf⟩ := sr_order m δ D
  exact OClass_of_val _ _ M hM (card_SRState_le m δ D) htr hwf

theorem sr_H_le : sr_H_le_stmt := by
  intro m δ D hδ
  obtain ⟨r, hr, hH⟩ := Finset.exists_mem_eq_sup (Finset.range (2 ^ m))
    ⟨0, Finset.mem_range.2 (by positivity)⟩ (alphaSR m δ D)
  unfold srH
  rw [hH]
  have h1 : (alphaSR m δ D r : ℝ) < (D : ℝ) * Real.exp (psiSR m δ r) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h2 : Real.exp (psiSR m δ r) ≤ ((3 / 2 : ℝ) * Real.exp δ) ^ m := by
    calc Real.exp (psiSR m δ r) ≤ Real.exp ((m : ℝ) * (Real.log (3 / 2) + δ)) :=
          Real.exp_le_exp.2 (psiSR_le m δ r hδ)
      _ = ((3 / 2 : ℝ) * Real.exp δ) ^ m := by
          rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num)]
  have hD : (0 : ℝ) ≤ D := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hD]

theorem sr_inAff : sr_inAff_stmt := by
  intro m δ D hD
  refine ⟨m, fun r => (alphaSR m δ D r : ℝ) / 2 ^ m, fun r => -((alphaSR m δ D r : ℝ) * r) / 2 ^ m,
    fun _ => 0, ?_, ?_⟩
  · intro r _
    apply div_pos _ (by positivity)
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have he : 1 ≤ Real.exp (psiSR m δ r) := Real.one_le_exp (psiSR_nonneg m δ r)
    have : (0 : ℝ) < (D : ℝ) * Real.exp (psiSR m δ r) := by nlinarith
    have hc : 0 < alphaSR m δ D r := Nat.ceil_pos.2 this
    exact_mod_cast hc
  · intro y x
    have key : ∀ z : ℕ, (alphaSR m δ D (z % 2 ^ m) : ℝ) / 2 ^ m * (z : ℝ) +
        -((alphaSR m δ D (z % 2 ^ m) : ℝ) * ((z % 2 ^ m : ℕ) : ℝ)) / 2 ^ m = (PhiSR m δ D z : ℝ) := by
      intro z
      have hz : (z : ℝ) = ((z % 2 ^ m : ℕ) : ℝ) + (2 : ℝ) ^ m * ((z / 2 ^ m : ℕ) : ℝ) := by
        have := Nat.mod_add_div z (2 ^ m)
        exact_mod_cast this.symm
      have hP : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      unfold PhiSR
      push_cast
      rw [hz]
      field_simp
      ring
    unfold AffRel
    rw [key y, key x]
    unfold srRel
    constructor
    · intro h; exact Or.inl (by exact_mod_cast h)
    · rintro (h | ⟨-, h⟩)
      · exact_mod_cast h
      · exact absurd h (lt_irrefl 0)

end Collatz.Buchi.R3.SRUp
