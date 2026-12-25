/- The assembly module, built from the upstream modules `U_…` (no `sorry`). -/
import CollatzProof.Buchi.R3.H4.Defs
import CollatzProof.Buchi.R3.H4.U_U2b
import CollatzProof.Buchi.R3.H4.U_U6
import CollatzProof.Buchi.R3.H4.U_U9
import CollatzProof.Buchi.R3.H4.U_U11a
import CollatzProof.Buchi.R3.H4.U_U12

/-!
# Assembly of the explicit quantities of `R3/H4` (the quantitative corollaries of `H4.densS` and `H4.densSUp`)

Without `sorry`.
Auxiliary lemmas are in the namespace
`Collatz.Buchi.R3.H4.UU13`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

/-! The proof is an assembly from the upstream lemmas only. -/

/-- Main theorem: apply `lemma1_density.{0}` to the machine `eprec_machine_low`, and `densS_pos` to positive upper density. -/
theorem densS_explicit : densS_explicit_stmt.{u} := by
  intro σ _ k hk R N hN htrans hwf
  obtain ⟨n, D, hn, hD⟩ := eprec_machine_low hk hN
  have h1 := lemma1_density.{0} hk D (EPrec R) hD (densS_pos hk hN htrans hwf)
  rw [Fintype.card_fin] at h1
  obtain ⟨X0, hX⟩ := h1
  exact ⟨X0, fun X hX' => (hX X hX').trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))⟩

/-- Main theorem. -/
theorem densSUp_explicit : densSUp_explicit_stmt.{u} := by
  intro σ _ k hk R A hA htrans hwf
  obtain ⟨n, D, hn, hD⟩ := eprec_machine_up hk hA
  have h1 := lemma1_density.{0} hk D (EPrec R) hD (densSUp_pos hk hA htrans hwf)
  rw [Fintype.card_fin] at h1
  obtain ⟨X0, hX⟩ := h1
  exact ⟨X0, fun X hX' => (hX X hX').trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))⟩

/-- Main theorem (the written proof's quantitative form for even bases): `C k := 128 k^2` (`eprec_machine_low_even`). -/
theorem densS_quant_paper : densS_quant_paper_stmt.{u} := by
  refine ⟨fun k => 128 * k ^ 2, ?_⟩
  intro σ _ k hk he R N hN htrans hwf
  obtain ⟨n, D, hn, hD⟩ := eprec_machine_low_even hk he hN
  refine ⟨⟨n, D, by simpa [mul_assoc] using hn, hD⟩, ?_⟩
  have h1 := lemma1_density.{0} hk D (EPrec R) hD (densS_pos hk hN htrans hwf)
  rw [Fintype.card_fin] at h1
  obtain ⟨X0, hX⟩ := h1
  exact ⟨X0, fun X hX' => (hX X hX').trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega) (by simp only [mul_assoc] at hn ⊢; omega)))⟩

/-- Main theorem (the version for leading-digit alignment of the paper's quantitative form): `g k N := k^(2 fUp k N + 2)`. -/
theorem densSUp_quant_paper : densSUp_quant_paper_stmt.{u} := by
  refine ⟨fun k N => k ^ (2 * fUp k N + 2), ?_⟩
  intro σ _ k hk R A hA htrans hwf
  obtain ⟨n, D, -, hD⟩ := eprec_machine_up hk hA
  refine ⟨⟨n, D, hD⟩, Nat.one_le_pow _ _ (by omega), ?_⟩
  obtain ⟨X0, hX⟩ := densSUp_explicit hk hA htrans hwf
  exact ⟨X0, fun X hX' => (Nat.mul_le_mul_right X (show 1 ≤ k - 1 by omega)).trans (hX X hX')⟩

end Collatz.Buchi.R3.H4
