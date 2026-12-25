/-
The module `U_REV2` of `R3/R5E` (with measure-theoretic tools).
Proves `rev_ergodic` and `rev_integral_cls`.

Route (put in the form of Mathlib's extreme points):
* The cylinders `UREV2.cyl L w` $= \{\omega \mid \omega_i = w_i\ (i < L)\}$ and the empty set form a π-system generating `MeasurableSpace.pi`
  (the preimage of a coordinate is a finite union of cylinders of length $i+1$). A finite measure is determined by its cylinder values (`UREV2.cyl_ext`).
* `rev_ergodic`: by Mathlib's `Ergodic.of_mem_extremePoints`, show that $\rho$ is an extreme point of the set of invariant probability measures.
  Let $\rho = a\rho_1 + b\rho_2$ ($a, b > 0$, $a + b = 1$, $\rho_1, \rho_2$ invariant probability measures). Taking by `rev_exists` (`U_REV1.lean`)
  reversals $\sigma_1, \sigma_2$ of $\rho_1, \rho_2$, on cylinders $a\sigma_1[w] + b\sigma_2[w] = a\rho_1[w^R] + b\rho_2[w^R]
  = \rho[w^R] = \nu[w]$, so $a\sigma_1 + b\sigma_2 = \nu$. Since $\nu$ is ergodic it is an extreme point (`Ergodic.mem_extremePoints`), so
  $\sigma_1 = \nu$. Hence $\rho_1[u] = \sigma_1[u^R] = \nu[u^R] = \rho[u]$, and $\rho_1 = \rho$.
  (The same content as the informal route "reverse the conditional measure on an invariant set and use `Ergodic.eq_of_absolutelyContinuous`": Mathlib's
  `Ergodic.mem_extremePoints` is derived from `eq_of_absolutelyContinuous_measure_univ_eq`.)
* `rev_integral_cls`: with $L = 1$ in `IsRev`, the image measures of coordinate 0 agree pointwise; then `integral_map`.

Imports: `Mathlib.Dynamics.Ergodic.Extreme` is added to the two import lines (the home of `Ergodic.of_mem_extremePoints` and `Ergodic.mem_extremePoints`;
it is not in the closure of `Statements`).
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_REV1
import Mathlib.Dynamics.Ergodic.Extreme

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E.UREV2

open MeasureTheory Collatz.Buchi.R3.R5E
open scoped ENNReal

/-- The cylinder of length `L`, $\{\omega \mid \omega_i = w_i\ (i < L)\}$. -/
def cyl {n : ℕ} (L : ℕ) (w : ℕ → Fin n) : Set (ℕ → Fin n) := {ω | ∀ i < L, ω i = w i}

/-- Reversing a word within length `L`: $i \mapsto w_{L-1-i}$. -/
def rv {n : ℕ} (L : ℕ) (w : ℕ → Fin n) : ℕ → Fin n := fun i => w (L - 1 - i)

/-- Reading `IsRev` in terms of cylinders (by definition). -/
lemma isRev_iff {n : ℕ} (ν ρ : Measure (ℕ → Fin n)) :
    IsRev ν ρ ↔ ∀ (L : ℕ) (w : ℕ → Fin n), ρ (cyl L w) = ν (cyl L (rv L w)) := Iff.rfl

/-- Reversing twice returns the cylinder to itself. -/
lemma cyl_rv_rv {n : ℕ} (L : ℕ) (w : ℕ → Fin n) : cyl L (rv L (rv L w)) = cyl L w := by
  ext ω
  simp only [cyl, rv, Set.mem_ofPred_eq]
  refine forall₂_congr fun i hi => ?_
  have : L - 1 - (L - 1 - i) = i := by omega
  rw [this]

lemma measurableSet_cyl {n : ℕ} (L : ℕ) (w : ℕ → Fin n) : MeasurableSet (cyl L w) := by
  have : cyl L w = ⋂ i, ⋂ (_ : i < L), (fun ω : ℕ → Fin n => ω i) ⁻¹' {w i} := by
    ext ω; simp [cyl]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurable_pi_apply i (measurableSet_singleton _)

/-- The empty set together with all cylinders. -/
def cylSys (n : ℕ) : Set (Set (ℕ → Fin n)) := {s | s = ∅ ∨ ∃ (L : ℕ) (w : ℕ → Fin n), s = cyl L w}

lemma isPiSystem_cylSys (n : ℕ) : IsPiSystem (cylSys n) := by
  rintro s hs t ht ⟨ω, hωs, hωt⟩
  right
  rcases hs with rfl | ⟨L₁, w₁, rfl⟩
  · exact absurd hωs (Set.notMem_empty ω)
  rcases ht with rfl | ⟨L₂, w₂, rfl⟩
  · exact absurd hωt (Set.notMem_empty ω)
  refine ⟨max L₁ L₂, ω, ?_⟩
  ext ω'
  simp only [cyl, Set.mem_inter_iff, Set.mem_ofPred_eq] at hωs hωt ⊢
  constructor
  · rintro ⟨h₁, h₂⟩ i hi
    rcases lt_max_iff.mp hi with hi | hi
    · rw [h₁ i hi, hωs i hi]
    · rw [h₂ i hi, hωt i hi]
  · intro h
    exact ⟨fun i hi => (h i (lt_max_of_lt_left hi)).trans (hωs i hi),
      fun i hi => (h i (lt_max_of_lt_right hi)).trans (hωt i hi)⟩

/-- The set of points whose coordinate `i` is in a set `A` is a (finite) union of cylinders of length `i + 1`. -/
lemma eval_preimage_eq {n : ℕ} (i : ℕ) (A : Set (Fin n)) :
    Function.eval i ⁻¹' A =
      ⋃ (v : Fin (i + 1) → Fin n), ⋃ (_ : v (Fin.last i) ∈ A),
        cyl (i + 1) (fun j => v ⟨min j i, by omega⟩) := by
  ext ω
  simp only [Set.mem_preimage, Function.eval, Set.mem_iUnion, cyl, Set.mem_ofPred_eq]
  constructor
  · intro hω
    refine ⟨fun j => ω j, by simpa [Fin.last] using hω, fun j hj => ?_⟩
    have : min j i = j := by omega
    simp [this]
  · rintro ⟨v, hv, hω⟩
    have h := hω i (by omega)
    have e : (⟨min i i, by omega⟩ : Fin (i + 1)) = Fin.last i := by ext; simp
    rw [h, e]
    exact hv

lemma generateFrom_cylSys (n : ℕ) :
    (inferInstance : MeasurableSpace (ℕ → Fin n)) = MeasurableSpace.generateFrom (cylSys n) := by
  apply le_antisymm
  · show (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin n)) ≤ _
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_le ?_
    rintro B ⟨i, A, -, rfl⟩
    rw [eval_preimage_eq i A]
    exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ =>
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨i + 1, _, rfl⟩)
  · refine MeasurableSpace.generateFrom_le ?_
    rintro s (rfl | ⟨L, w, rfl⟩)
    · exact MeasurableSet.empty
    · exact measurableSet_cyl L w

/-- A finite measure is determined by its cylinder values. -/
lemma cyl_ext {n : ℕ} (μ ν : Measure (ℕ → Fin n)) [IsFiniteMeasure μ]
    (h : ∀ (L : ℕ) (w : ℕ → Fin n), μ (cyl L w) = ν (cyl L w)) : μ = ν := by
  refine ext_of_generate_finite (cylSys n) (generateFrom_cylSys n) (isPiSystem_cylSys n) ?_ ?_
  · rintro s (rfl | ⟨L, w, rfl⟩)
    · simp
    · exact h L w
  · rcases isEmpty_or_nonempty (ℕ → Fin n) with hE | ⟨⟨w⟩⟩
    · rw [Set.univ_eq_empty_iff.mpr hE]
      simp
    · have : (Set.univ : Set (ℕ → Fin n)) = cyl 0 w := by
        ext ω; simp [cyl]
      rw [this]
      exact h 0 w

/-- The body of `rev_ergodic`: the form with the existence of reversals (in the form of `rev_exists` of `U_REV1.lean`) as a hypothesis. -/
theorem rev_ergodic_of_exists {n : ℕ}
    (hex : ∀ μ : Measure (ℕ → Fin n), IsProbabilityMeasure μ → MeasurePreserving shiftSeq μ μ →
      ∃ σ : Measure (ℕ → Fin n), IsProbabilityMeasure σ ∧ MeasurePreserving shiftSeq σ σ ∧ IsRev μ σ)
    (ν ρ : Measure (ℕ → Fin n)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hν : Ergodic shiftSeq ν) (hρ : MeasurePreserving shiftSeq ρ ρ) (hr : IsRev ν ρ) :
    Ergodic shiftSeq ρ := by
  have hr' := (isRev_iff ν ρ).mp hr
  apply Ergodic.of_mem_extremePoints
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨hρ, inferInstance⟩, ?_⟩
  rintro ρ₁ ⟨h₁, hp₁⟩ ρ₂ ⟨h₂, hp₂⟩ ⟨a, b, ha, hb, hab, hρeq⟩
  obtain ⟨σ₁, hσp₁, hσ₁, hr₁⟩ := hex ρ₁ hp₁ h₁
  obtain ⟨σ₂, hσp₂, hσ₂, hr₂⟩ := hex ρ₂ hp₂ h₂
  have hr₁' := (isRev_iff ρ₁ σ₁).mp hr₁
  have hr₂' := (isRev_iff ρ₂ σ₂).mp hr₂
  -- The convex combination of the reversals is `ν`
  have hνeq : a • σ₁ + b • σ₂ = ν := by
    refine (cyl_ext ν _ fun L w => ?_).symm
    have e := hr' L (rv L w)
    rw [cyl_rv_rv] at e
    rw [← e, ← hρeq]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [hr₁' L w, hr₂' L w]
  have hσ₁ν : σ₁ = ν :=
    (mem_extremePoints_iff_left.mp hν.mem_extremePoints).2 σ₁ ⟨hσ₁, hσp₁⟩ σ₂ ⟨hσ₂, hσp₂⟩
      ⟨a, b, ha, hb, hab, hνeq⟩
  -- Reverse once more to get `ρ₁ = ρ`
  have := hp₁
  refine cyl_ext ρ₁ ρ fun L u => ?_
  have e1 := hr₁' L (rv L u)
  rw [cyl_rv_rv, hσ₁ν] at e1
  rw [← e1, hr' L u]

end Collatz.Buchi.R3.R5E.UREV2

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

/-- Reversal preserves ergodicity (reversing the conditional measure on an invariant set $A$ of $\rho$ gives an invariant
measure absolutely continuous with respect to $\nu$, equal to $\nu$ by `Ergodic.eq_of_absolutelyContinuous`). -/
theorem rev_ergodic {n : ℕ} (ν ρ : Measure (ℕ → Fin n)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hν : Ergodic shiftSeq ν) (hρ : MeasurePreserving shiftSeq ρ ρ) (hr : IsRev ν ρ) : Ergodic shiftSeq ρ :=
  UREV2.rev_ergodic_of_exists (fun μ hμ hμs => @rev_exists n μ hμ hμs) ν ρ hν hρ hr

/-- The weights of one-letter cylinders of the reversed measure equal the original ones ($L = 1$ in `IsRev`). The integral form. -/
theorem rev_integral_cls {n : ℕ} (ν ρ : Measure (ℕ → Fin n)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hr : IsRev ν ρ) (F : Fin n → ℝ) : ∫ ω, F (ω 0) ∂ρ = ∫ ω, F (ω 0) ∂ν := by
  have hm : Measurable (fun ω : ℕ → Fin n => ω 0) := measurable_pi_apply 0
  have hmap : ρ.map (fun ω => ω 0) = ν.map (fun ω => ω 0) := by
    rw [Measure.ext_iff_singleton]
    intro s
    rw [Measure.map_apply hm (measurableSet_singleton s), Measure.map_apply hm (measurableSet_singleton s)]
    have e : (fun ω : ℕ → Fin n => ω 0) ⁻¹' {s} = {ω | ∀ i < 1, ω i = (fun _ => s) i} := by
      ext ω; simp
    have e' : (fun ω : ℕ → Fin n => ω 0) ⁻¹' {s} = {ω | ∀ i < 1, ω i = (fun _ => s) (1 - 1 - i)} := by
      ext ω; simp
    exact (congrArg ρ e).trans ((hr 1 (fun _ => s)).trans (congrArg ν e'.symm))
  have hF : ∀ μ : Measure (Fin n), AEStronglyMeasurable F μ := fun μ =>
    (measurable_of_countable F).aestronglyMeasurable
  rw [← integral_map hm.aemeasurable (hF _), hmap, integral_map hm.aemeasurable (hF _)]

end Collatz.Buchi.R3.R5E
