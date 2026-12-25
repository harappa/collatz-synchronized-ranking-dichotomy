/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_W3`.

Route: $\mathcal F := \mathcal F_\psi$ (the classes with positive edges, the same expression as the set of `rotation_count`). By the contrapositive
of `edge_limit`, the set of points that do not fail in each class of $\mathcal F$ is finite; let $B$ be the larger of an upper bound $b$ of their union and 2.
`window_lb` follows from the strong form, `tailPr_zero` and the nonnegativity of the subtracted term; `window_ratio` from `ladder_le_pos` and `ldens_ge`.
-/
import CollatzProof.Buchi.R3.LexMax.U_W1
import CollatzProof.Buchi.R3.LexMax.U_W2
import CollatzProof.Buchi.R3.LexMax.U_B2
import CollatzProof.Buchi.R3.LexMax.U_B3

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

theorem window_lb_strong : window_lb_strong_stmt := by
  intro m hm ψ η hη R hR
  set F := (Finset.range (2 ^ (m + 1))).filter
      (fun u => 0 < wt u + ψ (Collatz.Buchi.T u % 2 ^ m) - ψ (u % 2 ^ m)) with hF
  -- In each class of F, the set of points that do not fail is finite (the contrapositive of `edge_limit`)
  have hfin : ∀ u ∈ (F : Set ℕ),
      {x | x % 2 ^ (m + 1) = u ∧ 2 < x ∧ R (Collatz.Buchi.T x) x}.Finite := by
    intro u hu
    rw [Finset.mem_coe, hF, Finset.mem_filter, Finset.mem_range] at hu
    by_contra hinf
    have := edge_limit m ψ η hη R hR u hu.1 hinf
    linarith [hu.2]
  have hU : (⋃ u ∈ (F : Set ℕ),
      {x | x % 2 ^ (m + 1) = u ∧ 2 < x ∧ R (Collatz.Buchi.T x) x}).Finite :=
    Set.Finite.biUnion F.finite_toSet hfin
  obtain ⟨b, hb⟩ := hU.bddAbove
  refine ⟨F, max b 2, ?_, ?_, rotation_count m hm ψ⟩
  · intro r hr
    rw [hF, Finset.mem_filter, Finset.mem_range] at hr
    exact hr.1
  · intro x hx hxF
    have h2x : 2 < x := lt_of_le_of_lt (le_max_right _ _) hx
    refine ⟨h2x, ?_⟩
    intro hRx
    have hmem : x ∈ ⋃ u ∈ (F : Set ℕ),
        {x | x % 2 ^ (m + 1) = u ∧ 2 < x ∧ R (Collatz.Buchi.T x) x} := by
      rw [Set.mem_iUnion₂]
      exact ⟨x % 2 ^ (m + 1), hxF, rfl, h2x, hRx⟩
    have hxb : x ≤ b := hb hmem
    have := le_max_left b 2
    omega

theorem window_lb : window_lb_stmt := by
  intro m hm ψ η hη R hR
  obtain ⟨F, B, hFr, hFE, hcnt⟩ := window_lb_strong m hm ψ η hη R hR
  refine ⟨F, B, hFr, hFE, ?_, ?_⟩
  · have := LDGeR_of_contains (2 ^ (m + 1)) Nat.one_le_two_pow F hFr B (EPrec R) hFE
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
  · rw [tailPr_zero]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hc : (posCnt (m + 1) : ℝ) ≤ ((m : ℝ) + 1) * (F.card : ℝ) := by exact_mod_cast hcnt
    have hp : 0 ≤ (2 : ℝ) ^ ((m + 1) / 2 + 1) / (2 : ℝ) ^ (m + 1) := by positivity
    calc (1 / ((m : ℝ) + 1)) *
          ((posCnt (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ ((m + 1) / 2 + 1) / (2 : ℝ) ^ (m + 1))
        ≤ (1 / ((m : ℝ) + 1)) * ((posCnt (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = ((1 / ((m : ℝ) + 1)) * (posCnt (m + 1) : ℝ)) / (2 : ℝ) ^ (m + 1) := by ring
      _ ≤ (F.card : ℝ) / (2 : ℝ) ^ (m + 1) := by
          rw [div_le_div_iff_of_pos_right h2]
          calc (1 / ((m : ℝ) + 1)) * (posCnt (m + 1) : ℝ)
              ≤ (1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) * (F.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hc (by positivity)
            _ = (F.card : ℝ) := by field_simp

theorem window_ratio : window_ratio_stmt := by
  intro m hm ψ η hη R hR
  obtain ⟨F, B, hFr, hFE, hcnt⟩ := window_lb_strong m hm ψ η hη R hR
  have hL := LDGeR_of_contains (2 ^ (m + 1)) Nat.one_le_two_pow F hFr B (EPrec R) hFE
  have hd := ldens_ge _ _ hL
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hd
  have hlp := ladder_le_pos (m + 1) (by omega)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have hc : (ladderCnt (m + 1) : ℝ) ≤ ((m : ℝ) + 1) * (F.card : ℝ) := by
    exact_mod_cast hlp.trans hcnt
  have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  calc (ladderCnt (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1)
      ≤ ((m : ℝ) + 1) * (F.card : ℝ) / (2 : ℝ) ^ (m + 1) := by gcongr
    _ = ((m : ℝ) + 1) * ((F.card : ℝ) / (2 : ℝ) ^ (m + 1)) := by ring
    _ ≤ ((m : ℝ) + 1) * ldens (EPrec R) := mul_le_mul_of_nonneg_left hd hm1

end Collatz.Buchi.R3.LexMax
