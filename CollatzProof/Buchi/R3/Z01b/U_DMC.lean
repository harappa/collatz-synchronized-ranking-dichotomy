/-
An implementation of module `U_DMC`.
-/
import CollatzProof.Buchi.R3.Z01b.Statements
import CollatzProof.Buchi.R3.Z01.U_DM

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

namespace UDMC

variable {α : Type u} [Preorder α] [DecidableEq α]

/-- A maximal element among the elements above `y` in a finite multiset. -/
lemma exists_max_above (Z : Multiset α) (y : α) (h : ∃ z ∈ Z, y < z) :
    ∃ x ∈ Z, y < x ∧ ∀ z ∈ Z, y < z → ¬ x < z := by
  classical
  set s : Finset α := (Z.toFinset).filter (fun z => y < z) with hs
  have hne : s.Nonempty := by
    obtain ⟨z, hz, hyz⟩ := h
    exact ⟨z, by simp [hs, hz, hyz]⟩
  obtain ⟨x, hxs, hmax⟩ := s.exists_maximal hne
  have hx : x ∈ Z ∧ y < x := by simpa [hs] using hxs
  refine ⟨x, hx.1, hx.2, fun z hz hyz hxz => ?_⟩
  have hzs : z ∈ s := by simp [hs, hz, hyz]
  exact (lt_iff_le_not_ge.mp hxz).2 (hmax hzs hxz.le)

/-- In a nonempty finite multiset, it is not the case that every element has an element above it. -/
lemma not_all_above (Z : Multiset α) (hZ : Z ≠ 0) (h : ∀ y ∈ Z, ∃ z ∈ Z, y < z) : False := by
  classical
  have hne : (Z.toFinset).Nonempty := by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hZ
    exact ⟨a, by simpa using ha⟩
  obtain ⟨x, hxs, hmax⟩ := (Z.toFinset).exists_maximal hne
  have hx : x ∈ Z := by simpa using hxs
  obtain ⟨z, hz, hxz⟩ := h x hx
  exact (lt_iff_le_not_ge.mp hxz).2 (hmax (by simpa using hz) hxz.le)

end UDMC

open UDMC in
/-- Equivalence of the Mathlib form and the Huet–Oppen form (strict partial order, finite multisets). -/
theorem dmlt_iff_count {α : Type u} [Preorder α] [DecidableEq α] (N M : Multiset α) :
    Multiset.IsDershowitzMannaLT N M ↔
      N ≠ M ∧ ∀ y, M.count y < N.count y → ∃ x, y < x ∧ N.count x < M.count x := by
  constructor
  · rintro ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩
    have hZ0 : Z ≠ 0 := by simpa using hZ
    refine ⟨fun hEq => ?_, fun y hy => ?_⟩
    · have hYZeq : Y = Z := (add_right_inj X).mp hEq
      subst hYZeq
      exact not_all_above Y hZ0 hYZ
    · simp only [Multiset.count_add] at hy
      have hyY : y ∈ Y := Multiset.count_pos.mp (by omega)
      obtain ⟨x, hxZ, hyx, hmax⟩ := exists_max_above Z y (hYZ y hyY)
      refine ⟨x, hyx, ?_⟩
      simp only [Multiset.count_add]
      by_contra hle
      have hxY : x ∈ Y := by
        have : 0 < Z.count x := Multiset.count_pos.mpr hxZ
        exact Multiset.count_pos.mp (by omega)
      obtain ⟨z, hz, hxz⟩ := hYZ x hxY
      exact hmax z hz (lt_trans hyx hxz) hxz
  · rintro ⟨hne, hHO⟩
    refine ⟨N ∩ M, N - M, M - N, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hMN : M - N = 0 := by simpa using h0
      have hle : ∀ a, M.count a ≤ N.count a := fun a => by
        have := congrArg (Multiset.count a) hMN
        simp only [Multiset.count_sub, Multiset.count_zero] at this
        omega
      have hlt : ∃ y, M.count y < N.count y := by
        by_contra hno
        push Not at hno
        exact hne (Multiset.ext.mpr fun a => le_antisymm (hno a) (hle a))
      obtain ⟨y, hy⟩ := hlt
      obtain ⟨x, -, hx⟩ := hHO y hy
      have := hle x
      omega
    · ext a
      simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
      omega
    · ext a
      simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
      omega
    · intro y hy
      have hy' : M.count y < N.count y := by
        have := Multiset.count_pos.mpr hy
        simp only [Multiset.count_sub] at this
        omega
      obtain ⟨x, hyx, hx⟩ := hHO y hy'
      refine ⟨x, Multiset.count_pos.mp ?_, hyx⟩
      simp only [Multiset.count_sub]
      omega

/-- The counting form of `≤` (when `N = M`, the right-hand side holds vacuously). -/
theorem dmle_iff_count {α : Type u} [Preorder α] [DecidableEq α] (N M : Multiset α) :
    DMle N M ↔ ∀ y, M.count y < N.count y → ∃ x, y < x ∧ N.count x < M.count x := by
  constructor
  · rintro (h | rfl)
    · exact ((dmlt_iff_count N M).mp h).2
    · intro y hy; exact absurd hy (lt_irrefl _)
  · intro h
    by_cases hNM : N = M
    · exact Or.inr hNM
    · exact Or.inl ((dmlt_iff_count N M).mpr ⟨hNM, h⟩)

/-- The count in a restriction. -/
theorem count_restr {α : Type u} [DecidableEq α] (U : Set α) (N : Multiset α) (x : α) :
    (x ∈ U → (restr U N).count x = N.count x) ∧ (x ∉ U → (restr U N).count x = 0) := by
  classical
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · unfold restr
    rw [Multiset.count_filter_of_pos hx]
  · unfold restr
    rw [Multiset.count_filter_of_neg hx]

end Collatz.Buchi.R3.Z01b
