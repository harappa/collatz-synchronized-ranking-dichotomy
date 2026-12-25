/-
Implementation of module `U_O2` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms) (no holes
in the proofs; adapted from earlier Lean code: `r5OC_of`, `r5O_cf_w_of`, `ratPolytope_phiLin`). `r5OC`: part 1 of Lemma `R5N.r5N_*` (`r5N_1C`,
module `U_N1`), `semilinear_closure_conv` (module `U_O1`), Corollary `R5N.r5Lp` (`r5LpC`, module `U_LP`). `r5O_cf`: apply the hypothesis `ParikhHullHyp`
of the statement to $P'$ ($P'$ does not contain the empty word), then `r5N_1C` and `r5LpC` (not through `semilinear_closure_conv`).
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_FREQ
import CollatzProof.Buchi.R3.R5N.U_N1
import CollatzProof.Buchi.R3.R5N.U_LP
import CollatzProof.Buchi.R3.R5N.U_O1

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N.UO2

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A Collatz.Buchi.R3.R5N MeasureTheory Filter Topology

/-- The image under `phiLin` of a polytope with rational vertices is a polytope with rational vertices (`phiVec` has integer values). -/
theorem ratPolytope_phiLin {p K M' : ℕ} (G : P2Map p K M') {S : Set (Fin (p ^ K * M') → ℝ)}
    (hS : R5E.RatPolytope S) : R5E.RatPolytope (phiLin G '' S) := by
  classical
  obtain ⟨F, hF, rfl⟩ := hS
  let f : (Fin (p ^ K * M') → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := phiLin G
      map_add' := by
        intro x y; funext i; simp [phiLin, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x; funext i; simp [phiLin, Finset.mul_sum, mul_assoc] }
  refine ⟨F.image (phiLin G), ?_, ?_⟩
  · intro v hv i
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    choose q hq using hF w hw
    refine ⟨∑ s, q s * (R5E.phiVec G s i : ℚ), ?_⟩
    simp [phiLin, hq]
  · rw [Finset.coe_image]
    exact LinearMap.image_convexHull f _

end Collatz.Buchi.R3.R5N.UO2

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

theorem r5OC : r5OC_stmt := by
  intro p K M' G hS
  have h1 := semilinear_closure_conv G hS
  obtain ⟨hF, hU⟩ := r5N_1C p K M' G
  have hFr : R5E.RatPolytope (FreqSetC G) := by rw [hF]; exact h1
  have hUr : R5E.RatPolytope (USetC G) := by rw [hU]; exact UO2.ratPolytope_phiLin G h1
  exact ⟨hFr, hUr, r5LpC p K M' G hUr⟩

theorem r5O_cf : r5O_cf_stmt := by
  intro p K M' G hPH hcf
  have hne : [] ∉ (show Language (Fin (p ^ K * M')) from {W | PerWord G W}) := by
    rintro ⟨hW, _⟩
    exact hW rfl
  have h1 := hPH _ _ hcf hne
  have heq : wfreq '' {w | w ∈ (show Language (Fin (p ^ K * M')) from {W | PerWord G W})} = PerFreq G := rfl
  rw [heq] at h1
  obtain ⟨_, hU⟩ := r5N_1C p K M' G
  apply r5LpC p K M' G
  rw [hU]
  exact UO2.ratPolytope_phiLin G h1

end Collatz.Buchi.R3.R5N
