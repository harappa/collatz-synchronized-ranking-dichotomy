/-
An implementation of module `U_PW3`.
-/
import CollatzProof.Buchi.R3.Z01b.Defs
import CollatzProof.Buchi.R3.Z01b.U_K1
import CollatzProof.Buchi.R3.Z01b.U_K2
import CollatzProof.Buchi.R3.Z01b.U_K3
import CollatzProof.Buchi.R3.Z01b.U_K4
import CollatzProof.Buchi.R3.Z01b.U_K5
import CollatzProof.Buchi.R3.Z01b.U_K6
import CollatzProof.Buchi.R3.Z01b.U_K7
import CollatzProof.Buchi.R3.Z01b.U_K8
import CollatzProof.Buchi.R3.Z01b.U_P3R
import CollatzProof.Buchi.R3.Z01b.U_P3Sa
import CollatzProof.Buchi.R3.Z01b.U_P3Sb
import CollatzProof.Buchi.R3.Z01b.U_FIN

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-! ## Module `U_PW3` -/

/-- The meaning of the check on an interval. -/
theorem okRange_sound (tbl : List Cert) (a k : ℕ) (h : okRange tbl a k = true) (c : ℕ)
    (h1 : a ≤ c) (h2 : c < a + k) : okCode tbl c = true := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    simp only [okRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (a + 1) h.2 (by omega) (by omega)

/-- The meaning of the check of one number: the classification is not 5, and if it is 4, the table has a witness that passes. -/
theorem okCode_spec (tbl : List Cert) (c : ℕ) (h : okCode tbl c = true) :
    classify c ≠ 5 ∧ (classify c = 4 → ∃ x y z, stageOK c x y z = true) := by
  simp only [okCode, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    beq_iff_eq] at h
  refine ⟨h.1, fun h4 => ?_⟩
  rcases h.2 with h' | ⟨r, -, hr1, hr2⟩
  · exact absurd h4 h'
  · subst hr1
    exact ⟨_, _, _, hr2⟩

theorem okAll : ∀ c, c < 46656 → okCode certTable c = true := by
  intro c hc
  have hall : ∀ t, t < 96 → okRange certTable (486 * t) 486 = true := by
    intro t ht
    have hj : t % 12 < 12 := Nat.mod_lt _ (by norm_num)
    have hdec : t = 12 * (t / 12) + t % 12 := (Nat.div_add_mod t 12).symm
    have hi : t / 12 < 8 := by omega
    interval_cases hq : t / 12
    · rw [hdec]; simpa using okK1 (t % 12) hj
    · rw [hdec]; simpa using okK2 (t % 12) hj
    · rw [hdec]; simpa using okK3 (t % 12) hj
    · rw [hdec]; simpa using okK4 (t % 12) hj
    · rw [hdec]; simpa using okK5 (t % 12) hj
    · rw [hdec]; simpa using okK6 (t % 12) hj
    · rw [hdec]; simpa using okK7 (t % 12) hj
    · rw [hdec]; simpa using okK8 (t % 12) hj
  exact okRange_sound certTable (486 * (c / 486)) 486 (hall (c / 486) (by omega)) c (by omega) (by omega)

namespace UPW3

theorem classify_le (c : ℕ) : classify c ≤ 5 := by
  unfold classify
  dsimp only
  split_ifs <;> omega

end UPW3

open UPW3 in
theorem pw3_close : pw3_close_stmt.{u} := by
  intro Q _ hQ M _ hL hRem
  obtain ⟨cd, hcd⟩ := exists_code_F hQ M
  obtain ⟨i, hi, hci⟩ := codeOf_surj cd
  subst hci
  set M' := (codeOf i).toL with hM'
  obtain ⟨hRB, hAB, hMB⟩ := transfer_F M M' hcd
  have hok := okCode_spec certTable i (okAll i hi)
  refine ⟨fun hNA R hC X0 hD => ?_, fun hA τ _ N R0 hN htr hwf X0 =>
    fin M hRem.1 hA τ N R0 hN htr hwf X0⟩
  have hle := classify_le i
  have hNA' : ¬ AllBdd M' := fun h => hNA (hAB.mpr h)
  rcases (show classify i = 0 ∨ classify i = 1 ∨ classify i = 2 ∨ classify i = 3 ∨ classify i = 4 by
      have := hok.1; omega) with h0 | h1 | h2 | h3 | h4
  · exact classify_0 i h0 (hRB.mp hRem.1)
  · exact hNA' (allBdd_of_noVals M' (classify_1 i h1))
  · exact classify_2 i h2 ((maxBdd_unit_iff hL M').mp (hMB.mp hRem.2))
  · exact hNA' (classify_3 i h3)
  · obtain ⟨x, y, z, hs⟩ := hok.2 h4
    obtain ⟨m, hm, hnot⟩ := stageOK_sound i x y z hs X0
    apply hnot
    rw [← dmle_unit_iff hL M' (T m) m, ← hcd (T m), ← hcd m]
    exact hC _ _ (hD m hm)

end Collatz.Buchi.R3.Z01b
