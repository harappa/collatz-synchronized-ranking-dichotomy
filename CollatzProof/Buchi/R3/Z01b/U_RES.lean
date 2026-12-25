/-
An implementation of module `U_RES`.
-/
import CollatzProof.Buchi.R3.Z01b.Statements
import CollatzProof.Buchi.R3.Z01b.U_DMC
import CollatzProof.Buchi.R3.Z01.U_DM

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-! ## Module `U_RES` (on top of `U_DMC`) -/

theorem res : res_stmt.{u} := by
  intro α _ _ V U N M hU hMV hle
  have hc := (dmle_iff_count N M).mp hle
  constructor
  · apply (dmle_iff_count _ _).mpr
    intro y hy
    by_cases hyU : y ∈ U
    · rw [(count_restr U M y).1 hyU, (count_restr U N y).1 hyU] at hy
      obtain ⟨x, hyx, hx⟩ := hc y hy
      have hxM : x ∈ M := Multiset.count_pos.mp (by omega)
      have hxU : x ∈ U := hU y hyU x (hMV x hxM) hyx
      refine ⟨x, hyx, ?_⟩
      rw [(count_restr U M x).1 hxU, (count_restr U N x).1 hxU]
      exact hx
    · rw [(count_restr U M y).2 hyU, (count_restr U N y).2 hyU] at hy
      exact absurd hy (lt_irrefl 0)
  · intro heq v hv
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hvx, hx⟩ := hc v hlt
    have hxM : x ∈ M := Multiset.count_pos.mp (by omega)
    have hxU : x ∉ U := by
      intro hxU
      have := congrArg (Multiset.count x) heq
      rw [(count_restr U N x).1 hxU, (count_restr U M x).1 hxU] at this
      omega
    exact hv x (hMV x hxM) hxU hvx

theorem layers : layers_stmt.{u, v} := by
  intro Q Γ _ M _ i
  refine ⟨?_, ?_⟩
  · induction i with
    | zero => intro x hx; simp [layerU] at hx
    | succ i ih =>
      intro x hx y hy hxy
      simp only [layerU, Set.mem_union, Set.mem_setOf_eq] at hx ⊢
      rcases hx with hx | ⟨-, hxn, hmax⟩
      · exact Or.inl (ih x hx y hy hxy)
      · by_contra hno
        push Not at hno
        exact hmax y hy hno.1 hxy
  · intro x hx y hy hyU
    simp only [layerV, layerU, Nat.add_sub_cancel, Set.mem_diff, Set.mem_union,
      Set.mem_setOf_eq] at hx
    rcases hx with ⟨hx | ⟨-, -, hmax⟩, hxn⟩
    · exact absurd hx hxn
    · exact hmax y hy hyU

theorem pw : pw_stmt.{u, v} := by
  intro Q Γ _ M _ U v hU hv hinf
  have hsupp : ∀ n x, x ∈ F M false n → x ∈ Vals M := fun n x hx => ⟨n, hx⟩
  have key : ∀ m, m ∈ setA M U ∪ setB M U v → ¬ DMle (F M false (T m)) (F M false m) := by
    intro m hm hle
    have hr := res (Vals M) U (F M false (T m)) (F M false m) hU (hsupp m) hle
    rcases hm with ⟨-, hA⟩ | ⟨-, hEq, hB⟩
    · exact hA hr.1
    · exact absurd (hr.2 hEq v hv) (not_le.mpr hB)
  have hS : (setA M U ∪ setB M U v).Infinite := by
    rcases hinf with h | h
    · exact h.mono Set.subset_union_left
    · exact h.mono Set.subset_union_right
  have first : ∀ X0 : ℕ, ∃ m, X0 < m ∧ ¬ DMle (F M false (T m)) (F M false m) := by
    intro X0
    obtain ⟨m, hm, hX⟩ := hS.exists_gt X0
    exact ⟨m, hX, key m hm⟩
  refine ⟨first, fun R hC X0 hD => ?_⟩
  obtain ⟨m, hX, hnot⟩ := first X0
  exact hnot (hC _ _ (hD m hX))

end Collatz.Buchi.R3.Z01b
