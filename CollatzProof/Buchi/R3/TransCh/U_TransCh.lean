/-
Implementation of module `U_TransCh` (a proof from the lemmas of the other modules only,
without `sorry`). Upstream it imports the implementations `U_…`.
-/
import CollatzProof.Buchi.R3.TransCh.Statements
import CollatzProof.Buchi.R3.TransCh.U_Core
import CollatzProof.Buchi.R3.TransCh.U_Count
import CollatzProof.Buchi.R3.TransCh.U_ChainB

set_option autoImplicit false

namespace Collatz.Buchi.R3.TransCh

open Collatz.Buchi

theorem transCh : transCh_stmt := by
  intro R hB D hD ιG ιH iG iH G E K hG H φ hH S hS X0 hcov
  obtain ⟨htrans, hwf, hdesc⟩ := hB
  obtain ⟨_, hlim, hcnt⟩ := chainSparse_sum H φ hH
  obtain ⟨B, hBlt⟩ := exists_B_of_tendsto hlim
  apply transCh_core ⟨htrans, hwf, hdesc⟩ hD G E K hG X0 B
  intro x hx y hy
  by_contra hno
  push Not at hno
  classical
  let N : Finset ℕ := (Finset.Icc 1 (B + 1)).filter (fun k => ∃ i, H i (y k) x)
  have hNsub : N ⊆ Finset.Icc 1 (B + 1) := Finset.filter_subset _ _
  have hNH : ∀ k ∈ N, (fun y x => ∃ i, H i y x) (y k) x := fun k hk => (Finset.mem_filter.mp hk).2
  have hcard : (N.card : ℝ) ≤ ∑ i, φ i (B + 1) := hcnt x (B + 1) y (by omega) hy N hNsub hNH
  have hcov' : ∀ k, 1 ≤ k → k ≤ B + 1 → (∃ i, H i (y k) x) ∨ S (y k) := by
    intro k hk1 hk2
    have hR := isChain_rel htrans hdesc (by omega) hy k hk1 hk2
    have hF := isChain_FD hy k hk1 hk2
    rcases hcov (y k) x hR hF with h | h | h | h
    · obtain ⟨l, hl⟩ := h
      exact absurd hl (hno k hk1 hk2 l)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hx
  have hstep : ∀ k, 1 ≤ k → k ≤ B → k ∉ N → k + 1 ∈ N := by
    intro k hk1 hk2 hkN
    have hkS : S (y k) := by
      rcases hcov' k hk1 (by omega) with h | h
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, h⟩) hkN
      · exact h
    have hnS := hS _ _ hkS (hy.2 k (by omega))
    rcases hcov' (k + 1) (by omega) (by omega) with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
    · exact absurd h hnS
  have h1 := count_shift N B hNsub hstep
  have h2 : ((B : ℝ) + 1) ≤ 2 * (N.card : ℝ) + 1 := by exact_mod_cast h1
  linarith

end Collatz.Buchi.R3.TransCh
