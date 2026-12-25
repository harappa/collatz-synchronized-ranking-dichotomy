/-
An implementation of module `U_MPD`.
-/
import CollatzProof.Buchi.R3.Z01b.Statements
import CollatzProof.Buchi.R3.Z01b.U_ZA
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.List

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-! ## Module `U_MPD` (on top of `U_ZA`) -/

/-- A long word contains a cycle within the number of states (pigeonhole). -/
theorem ZAut.exists_loop {α : Type u} {σ : Type v} [Fintype σ] (A : ZAut α σ) (s : σ) (w : List α)
    (hw : Fintype.card σ ≤ w.length) :
    ∃ a y b, w = a ++ y ++ b ∧ y ≠ [] ∧ (a ++ y).length ≤ Fintype.card σ ∧
      A.runFrom s (a ++ y) = A.runFrom s a := by
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card σ + 1) => A.runFrom s (w.take i)) (by simp)
  have key : ∀ i j : Fin (Fintype.card σ + 1), i.val < j.val →
      A.runFrom s (w.take i) = A.runFrom s (w.take j) →
      ∃ a y b, w = a ++ y ++ b ∧ y ≠ [] ∧ (a ++ y).length ≤ Fintype.card σ ∧
        A.runFrom s (a ++ y) = A.runFrom s a := by
    intro i j hlt heq
    have hj : j.val ≤ Fintype.card σ := by have := j.isLt; omega
    have h1 : w.take i ++ (w.take j).drop i = w.take j := by
      have : w.take i = (w.take j).take i := by rw [List.take_take, min_eq_left hlt.le]
      rw [this, List.take_append_drop]
    refine ⟨w.take i, (w.take j).drop i, w.drop j, ?_, ?_, ?_, ?_⟩
    · rw [h1, List.take_append_drop]
    · intro h
      have := congrArg List.length h
      simp only [List.length_drop, List.length_take, List.length_nil] at this
      omega
    · rw [h1, List.length_take]; omega
    · rw [h1]; exact heq.symm
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h hf
  · exact key j i h hf.symm

/-- If the alphabet is finite, an infinite language contains arbitrarily long words. -/
theorem ZAut.long_of_infinite {α : Type u} {σ : Type v} [Fintype α] (A : ZAut α σ)
    (h : A.Pos.Infinite) (L : ℕ) : ∃ w, w ∈ A.Pos ∧ L < w.length := by
  by_contra hno
  push Not at hno
  exact h ((List.finite_length_le α L).subset (fun w hw => hno w hw))

theorem mp : mp_stmt.{u, v} := by
  intro α σ _ _ A
  refine ⟨fun hinf => ?_, mp_mpr A⟩
  by_cases hi : ∃ s y, A.Useful s ∧ y ≠ [] ∧ A.runFrom s y = s ∧ 0 < A.wsum s y
  · exact Or.inl hi
  right
  push Not at hi
  have hno : ∀ s y, A.Useful s → y ≠ [] → A.runFrom s y = s → A.wsum s y ≤ 0 := hi
  refine ⟨hno, ?_⟩
  by_contra hw
  push Not at hw
  set n := Fintype.card σ with hn
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℤ, ∀ u : List α, u.length ≤ n → A.total u ≤ K := by
    obtain ⟨K, hK⟩ := ((List.finite_length_le α n).image A.total).bddAbove
    exact ⟨K, fun u hu => hK ⟨u, hu, rfl⟩⟩
  have claim : ∀ L : ℕ, ∀ w : List α, w.length ≤ L → A.acc (A.runFrom A.start w) →
      1 ≤ A.total w → (w.length : ℤ) ≤ n * (K + 1 - A.total w) + n := by
    intro L
    induction L with
    | zero =>
      intro w hwL hacc htot
      have h0 : w.length = 0 := by omega
      have hk := hK w (by omega)
      rw [h0, Nat.cast_zero]
      nlinarith [mul_nonneg hn0 (by linarith : (0 : ℤ) ≤ K + 1 - A.total w)]
    | succ L ih =>
      intro w hwL hacc htot
      by_cases hshort : w.length ≤ n
      · have hk := hK w hshort
        have : (w.length : ℤ) ≤ n := by exact_mod_cast hshort
        nlinarith [mul_nonneg hn0 (by linarith : (0 : ℤ) ≤ K + 1 - A.total w)]
      · push Not at hshort
        obtain ⟨a, y, b, hw_eq, hy, hlen, hcyc⟩ := ZAut.exists_loop A A.start w hshort.le
        set s := A.runFrom A.start a with hs
        have hcyc' : A.runFrom s y = s := by rw [hs, ← ZAut.runFrom_append]; exact hcyc
        have hrun : A.runFrom A.start w = A.runFrom s b := by
          rw [hw_eq, ZAut.runFrom_append, ZAut.runFrom_append, ← hs, hcyc']
        have huse : A.Useful s := ⟨⟨a, rfl⟩, b, by rw [← hrun]; exact hacc⟩
        have hle0 := hno s y huse hy hcyc'
        have hab : A.total (a ++ b) = A.wsum A.start a + A.wsum s b + A.fin (A.runFrom s b) := by
          unfold ZAut.total; rw [ZAut.wsum_append, ZAut.runFrom_append, ← hs]
        have htw : A.total w = A.total (a ++ b) + A.wsum s y := by
          rw [hab]; unfold ZAut.total
          rw [hrun, hw_eq, ZAut.wsum_append, ZAut.wsum_append, ZAut.runFrom_append, ← hs, hcyc']
          ring
        have hacc' : A.acc (A.runFrom A.start (a ++ b)) := by
          rw [ZAut.runFrom_append, ← hs, ← hrun]; exact hacc
        rcases lt_or_eq_of_le hle0 with hneg | hzero
        · have hy1 : 1 ≤ y.length := List.length_pos_iff.mpr hy
          have hwl : w.length = (a ++ b).length + y.length := by
            rw [hw_eq]; simp only [List.length_append]; omega
          have hlen' : (a ++ b).length ≤ L := by omega
          have ih' := ih (a ++ b) hlen' hacc' (by linarith)
          have hylen : (y.length : ℤ) ≤ n := by
            have : y.length ≤ n := by simp only [List.length_append] at hlen; omega
            exact_mod_cast this
          have hwl' : (w.length : ℤ) = ((a ++ b).length : ℤ) + (y.length : ℤ) := by exact_mod_cast hwl
          nlinarith [mul_nonneg hn0 (by linarith : (0 : ℤ) ≤ A.total (a ++ b) - A.total w - 1)]
        · have h := hw s y a b huse hy hcyc' hzero rfl (by rw [← hrun]; exact hacc)
          linarith
  apply hinf
  refine (List.finite_length_le α (n * K.toNat + n)).subset ?_
  intro w hwP
  obtain ⟨hacc, htot⟩ := hwP
  have h1 := claim w.length w le_rfl hacc (by omega)
  have hK' : (K : ℤ) ≤ (K.toNat : ℤ) := Int.self_le_toNat K
  show w.length ≤ n * K.toNat + n
  have : (w.length : ℤ) ≤ (n : ℤ) * K.toNat + n := by
    nlinarith [mul_nonneg hn0 (by linarith : (0 : ℤ) ≤ (K.toNat : ℤ) - (K + 1 - A.total w))]
  exact_mod_cast this

end Collatz.Buchi.R3.Z01b
