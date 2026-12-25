import CollatzProof.Buchi.R3.Paper2

/-! # Statement checks: `Wide.thm0`, `thm2`, `thm3` follow from `evenHD` and `Wide.thm1` without the type conditions

The declarations are in the namespace `Collatz.Buchi.R3.Sanity2.VA2S`.

These are finite checks and counterexamples, not proofs of the main theorems. -/

/-!
Follow-up to the hypothesis-usage and adversarial-reading checks: combining H8 (`evenGuard`, `evenHD`) with the wide form `Wide.thm1`, one gets that
(H$_D$) fails "for every base `k ≥ 2`, with `≺` transitive and well-founded, and `D` a nonempty union of classes".
From this, `Wide.thm0`, `Wide.thm2` and `Wide.thm3` follow in a few lines without the type conditions (T0, T0–T2, T1).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Sanity2.VA2S

open Collatz.Buchi Collatz.Buchi.R3

universe u

theorem classHD_all {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hwf : WellFounded R) {D : Set ℕ} {c : ℕ} (hDc : F56.ClassUnion D c) (hne : D.Nonempty) :
    ¬ F56.HD D R := by
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · exact H8.evenHD hk hev hN hwf hDc hne
  · obtain ⟨d, hd⟩ := hne
    exact Wide.thm1 (by omega) hodd hN htrans hwf (H8.containsClass_of_classUnion hDc hd)

/-- `Wide.thm0` with only "nonempty" in place of T0 (T0 includes nonemptiness). -/
example : Wide.thm0_stmt.{u} := by
  intro τ _ k hk R N hN htrans hwf D c hper h0
  exact classHD_all hk hN htrans hwf hper ⟨0, F56.Sanity.typeT0_zero_mem h0⟩

/-- `Wide.thm2` without the type condition `TypeT012` and without the form `k = 2^e k'`. -/
example : Wide.thm2_stmt.{u} := by
  intro τ _ k e k' he hk' _ hkk R N hN htrans hwf D c hper hne _
  have hk : 2 ≤ k := by
    rw [hkk]; calc 2 = 2 * 1 := by norm_num
      _ ≤ 2 ^ e * k' := Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)) (by omega)
  exact classHD_all hk hN htrans hwf hper hne

/-- `Wide.thm3` without the type condition `TypeT1` and without transitivity (via `evenHD`). -/
example : Wide.thm3_stmt.{u} := by
  intro τ _ e he R N hN _ hwf D c hper hne _
  have hk : 2 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
  have hev : 2 ^ e % 2 = 0 := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [pow_succ]; simp
  exact H8.evenHD hk hev hN hwf hper hne

/-- For even bases neither transitivity nor the type conditions are needed (`k = 2^e k'` in `Wide.thm2` is even). -/
example {τ : Type u} [Fintype τ] {k e k' : ℕ} (he : 1 ≤ e) (hkk : k = 2 ^ e * k') (hk' : 1 ≤ k')
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : F56.ClassUnion D c) (hne : D.Nonempty) : ¬ F56.HD D R := by
  have hev : k % 2 = 0 := by
    subst hkk; obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [pow_succ, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
  have hk : 2 ≤ k := by
    subst hkk; calc 2 = 2 * 1 := by norm_num
      _ ≤ 2 ^ e * k' := Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)) hk'
  exact H8.evenHD hk hev hN hwf hper hne

end Collatz.Buchi.R3.Sanity2.VA2S

