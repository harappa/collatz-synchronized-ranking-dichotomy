import CollatzProof.Buchi.R3.Paper2
import CollatzProof.Buchi.R3.F12.Sanity

/-! # Statement checks: forms with unused hypotheses dropped

The declarations are in the namespace `Collatz.Buchi.R3.Sanity2.VA2D`.

These are finite checks and counterexamples, not proofs of the main theorems. -/

/-!
Hypothesis-usage check: the statements with hypotheses that the proofs do not use removed are shown to follow from the existing theorems.
The statement files are not changed (the modified statements are written here).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Sanity2.VA2D

open Collatz.Buchi Collatz.Buchi.R3

universe u

/-! ## H8 -/

/-- `thm1Pow2_stmt` with transitivity and `1 ≤ c` removed. -/
def thm1Pow2_drop.{v} : Prop :=
  ∀ {τ : Type v} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, d0 < 2 ^ c → F56.ContainsClass D c d0 → ¬ F56.HD D R

theorem thm1Pow2_drop_ok : thm1Pow2_drop.{u} := by
  intro τ _ e he R N hN hwf D c d0 hd0 hD hH
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hev : 2 ^ e % 2 = 0 := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [pow_succ]; simp
  exact H8.evenGuard hk hev hN hwf hd0 hD 2 (H8.hdb_of_hd hH)

/-- The original statement follows from `thm1Pow2_drop` (the form with hypotheses removed is stronger). -/
example : thm1Pow2_drop.{u} → H8.thm1Pow2_stmt.{u} :=
  fun h _ _ _ he _ _ hN _ hwf _ _ _ _ hd0 hD => h he hN hwf hd0 hD

/-- `thm2Pow2_stmt` with transitivity, `1 ≤ c` and the type condition `TypeT012` removed (= the base-2^e case of `evenHD`). -/
def thm2Pow2_drop.{v} : Prop :=
  ∀ {τ : Type v} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, F56.ClassUnion D c → D.Nonempty → ¬ F56.HD D R

theorem thm2Pow2_drop_ok : thm2Pow2_drop.{u} := by
  intro τ _ e he R N hN hwf D c hDc hne
  obtain ⟨d, hd⟩ := hne
  exact thm1Pow2_drop_ok he hN hwf (Nat.mod_lt _ (by positivity)) (H8.containsClass_of_classUnion hDc hd)

example : thm2Pow2_drop.{u} → H8.thm2Pow2_stmt.{u} :=
  fun h _ _ _ he _ _ hN _ hwf _ _ _ hDc hne _ => h he hN hwf hDc hne

/-- `thm1All_stmt` with `1 ≤ c` and `d0 < 2^c` removed (even bases via evenGuard, odd bases via Wide.thm1). Transitivity is used for odd bases. -/
def thm1All_drop.{v} : Prop :=
  ∀ {τ : Type v} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, F56.ContainsClass D c d0 → ¬ F56.HD D R

theorem thm1All_drop_ok : thm1All_drop.{u} := by
  intro τ _ k hk R N hN htrans hwf D c d0 hD hH
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · -- Even bases: replace c by c + d0 + 1 and apply evenGuard
    have hlt : d0 < 2 ^ (c + d0 + 1) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    refine H8.evenGuard hk hev hN hwf (c := c + d0 + 1) (d0 := d0) hlt (fun m => ?_) 2 (H8.hdb_of_hd hH)
    have := hD (2 ^ (d0 + 1) * m)
    rwa [show 2 ^ c * (2 ^ (d0 + 1) * m) = 2 ^ (c + d0 + 1) * m by ring] at this
  · exact Wide.thm1 (by omega) hodd hN htrans hwf hD hH

/-! ## H7: `1 ≤ K` is used in the proof but can be dropped from the statement (the case K = 0 follows from the original form) -/

def thm2sharp_all_noK.{v} : Prop :=
  ∀ {τ : Type v} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B K : ℕ, ∃ x, F12.Good B x ∧ ∀ j, 1 ≤ j → j ≤ K → ¬ R (T^[j] x) x

theorem thm2sharp_all_noK_ok : thm2sharp_all_noK.{u} := by
  intro τ _ k hk R N hN htrans hirr B K
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨2 ^ B, F12.good_two_pow Nat.lt_two_pow_self, fun j h1 h2 => by omega⟩
  · exact H7.thm2sharp_all hk hN htrans hirr B K hK

def thm3k_all_noK.{v} : Prop :=
  ∀ {τ : Type v} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ B K : ℕ,
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x t, F12.Eligible B K x t → R (T^[t] x) x) →
      ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, F12.Good B (a i)) ∧ ∀ i j, i < j → R (a j) (a i)

theorem thm3k_all_noK_ok : thm3k_all_noK.{u} := by
  intro τ _ k hk B K R N hN helig
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact H7.thm3k_all hk B 1 le_rfl hN fun x t he => helig x t ⟨Nat.zero_le _, he.2⟩
  · exact H7.thm3k_all hk B K hK hN helig

/-! ## H5: `200 ≤ n` and `Even k` in `optB` are used (the forms without them are not checked). Transitivity is used in `shift` in `cnt`. -/

end Collatz.Buchi.R3.Sanity2.VA2D
