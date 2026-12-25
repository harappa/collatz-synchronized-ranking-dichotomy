/-
The module `U_REV1` of `R3/R5E`.
Proves the declaration `rev_exists` without leaving holes.

* `rev_exists`: an invariant probability measure $\nu$ for the shift $S$ on $\mathbb N \to \mathrm{Fin}\,n$ has a time-reversed invariant probability measure
  $\rho$ (the $\rho$-weight of a cylinder $[w_0 \cdots w_{L-1}]$ of length $L$ is the $\nu$-weight of the cylinder $[w_{L-1} \cdots w_0]$ of the reversed word).
  Route (a compactness route, using neither the Kolmogorov extension nor Ionescu-Tulcea):
  1. The pushforward $\rho_L := (R_L)_*\nu$ of the map $R_L$ reversing the first $L$ letters ($(R_L\omega)_i = \omega_{L-1-i}$ for $i < L$,
     otherwise $\omega_i$) satisfies, on cylinders of length $M \le L$, $\rho_L[w] = \nu\{\omega \mid \omega_{L-M+(M-1-i)} = w_i\} = \nu[w^R]$
     (removing the pullback by $S^{L-M}$ by invariance). If $M + 1 \le L$, the same value holds for $S^{-1}[w]$ (the shift is $L-1-M$).
  2. $\Omega = \mathbb N \to \mathrm{Fin}\,n$ is compact, so is the space of probability measures (Mathlib's `Prokhorov.lean`). Take an accumulation point
     $\rho$ of the sequence $(\rho_L)_L$. Cylinders and their pullbacks by $S$ are clopen, and $\mu \mapsto \mu(E)$ is continuous, so if the values of
     the sequence are eventually constant, the value at the accumulation point is that constant (Hausdorff). Hence $\rho[w] = \nu[w^R] = \rho(S^{-1}[w])$.
  3. Two finite measures agreeing on all cylinders are equal (the finite-dimensional marginals are determined by the values
     at points, and Mathlib's uniqueness of projective limits `IsProjectiveLimit.unique`). This gives $S_*\rho = \rho$.
* Imports: to `CollatzProof.Buchi.R3.R5E.Statements` are added Mathlib's `MeasureTheory.Measure.Prokhorov` (topology and compactness of the space of
  probability measures) and `MeasureTheory.Constructions.Projective` (uniqueness of projective limits)
  (with `Statements` alone, `ProbabilityMeasure` is not visible).
* The auxiliary lemma `continuous_apply_clopen` is a copy of `UBR3.continuous_apply_clopen` of `R3/R5N/U_BR3.lean` (copied because it is not visible from here).
-/
import CollatzProof.Buchi.R3.R5E.Statements
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Projective

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UREV1

/-! ## Cylinders, the shift and the reversal map -/

/-- The cylinder of length $L$, $\{\omega \mid \forall i < L,\ \omega_i = w_i\}$ (the set on the left-hand side of `IsRev`). -/
def cyl {n : ℕ} (L : ℕ) (w : ℕ → Fin n) : Set (ℕ → Fin n) := {ω | ∀ i < L, ω i = w i}

lemma continuous_restrictFin {n : ℕ} (L : ℕ) :
    Continuous (fun ω : ℕ → Fin n => fun l : Fin L => ω l) :=
  continuous_pi fun l => continuous_apply (l : ℕ)

lemma isClopen_cyl {n : ℕ} (L : ℕ) (w : ℕ → Fin n) : IsClopen (cyl L w) := by
  have h : cyl L w = (fun ω : ℕ → Fin n => fun l : Fin L => ω l) ⁻¹' {v | ∀ l : Fin L, v l = w l} := by
    ext ω
    simp only [cyl, Set.mem_setOf_eq, Set.mem_preimage]
    exact ⟨fun h l => h l l.2, fun h i hi => h ⟨i, hi⟩⟩
  rw [h]
  exact (isClopen_discrete _).preimage (continuous_restrictFin L)

lemma measurableSet_cyl {n : ℕ} (L : ℕ) (w : ℕ → Fin n) : MeasurableSet (cyl L w) :=
  (isClopen_cyl L w).isClosed.measurableSet

lemma continuous_shift {n : ℕ} : Continuous (shiftSeq : (ℕ → Fin n) → ℕ → Fin n) :=
  continuous_pi fun i => continuous_apply (i + 1)

lemma measurable_shift {n : ℕ} : Measurable (shiftSeq : (ℕ → Fin n) → ℕ → Fin n) :=
  continuous_shift.measurable

lemma iterate_shift_apply {α : Type*} (k : ℕ) (ω : ℕ → α) (j : ℕ) :
    (shiftSeq^[k] ω) j = ω (j + k) := by
  induction k generalizing ω with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    show ω (j + k + 1) = ω (j + (k + 1))
    rw [Nat.add_assoc]

/-- Shifting the window by invariance: $\nu\{\omega \mid \forall i < M,\ \omega_{k+(M-1-i)} = w_i\} = \nu[w^R]$. -/
lemma window {n : ℕ} (ν : Measure (ℕ → Fin n)) (hν : MeasurePreserving shiftSeq ν ν) (k M : ℕ)
    (w : ℕ → Fin n) :
    ν {ω | ∀ i < M, ω (k + (M - 1 - i)) = w i} = ν (cyl M (fun i => w (M - 1 - i))) := by
  have hset : {ω : ℕ → Fin n | ∀ i < M, ω (k + (M - 1 - i)) = w i} =
      shiftSeq^[k] ⁻¹' cyl M (fun i => w (M - 1 - i)) := by
    ext ω
    simp only [cyl, Set.mem_setOf_eq, Set.mem_preimage, iterate_shift_apply]
    constructor
    · intro h j hj
      have := h (M - 1 - j) (by omega)
      rw [show k + (M - 1 - (M - 1 - j)) = j + k by omega] at this
      exact this
    · intro h i hi
      have := h (M - 1 - i) (by omega)
      rw [show M - 1 - (M - 1 - i) = i by omega] at this
      rw [show k + (M - 1 - i) = M - 1 - i + k by omega]
      exact this
  rw [hset]
  exact (hν.iterate k).measure_preimage (measurableSet_cyl M _).nullMeasurableSet

/-- The map $R_L$ reversing the first $L$ letters. -/
def revMap {n : ℕ} (L : ℕ) (ω : ℕ → Fin n) : ℕ → Fin n := fun i => if i < L then ω (L - 1 - i) else ω i

lemma measurable_revMap {n : ℕ} (L : ℕ) : Measurable (revMap L : (ℕ → Fin n) → ℕ → Fin n) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i < L
  · simp only [revMap, h, ↓reduceIte]
    exact measurable_pi_apply _
  · simp only [revMap, h, ↓reduceIte]
    exact measurable_pi_apply _

/-- The approximating sequence $\rho_L = (R_L)_*\nu$ (probability measures). -/
noncomputable def approx {n : ℕ} (ν : Measure (ℕ → Fin n)) [IsProbabilityMeasure ν] (L : ℕ) :
    ProbabilityMeasure (ℕ → Fin n) :=
  ⟨ν.map (revMap L), inferInstance⟩

lemma approx_cyl {n : ℕ} (ν : Measure (ℕ → Fin n)) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving shiftSeq ν ν) {M L : ℕ} (hML : M ≤ L) (w : ℕ → Fin n) :
    ((approx ν L : ProbabilityMeasure (ℕ → Fin n)) : Measure (ℕ → Fin n)) (cyl M w) =
      ν (cyl M (fun i => w (M - 1 - i))) := by
  show (ν.map (revMap L)) (cyl M w) = _
  rw [Measure.map_apply (measurable_revMap L) (measurableSet_cyl M w), ← window ν hν (L - M) M w]
  congr 1
  ext ω
  simp only [cyl, Set.mem_preimage, Set.mem_setOf_eq, revMap]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [ite_eq_left (by omega), show L - 1 - i = L - M + (M - 1 - i) by omega]

lemma approx_shift_cyl {n : ℕ} (ν : Measure (ℕ → Fin n)) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving shiftSeq ν ν) {M L : ℕ} (hML : M + 1 ≤ L) (w : ℕ → Fin n) :
    ((approx ν L : ProbabilityMeasure (ℕ → Fin n)) : Measure (ℕ → Fin n)) (shiftSeq ⁻¹' cyl M w) =
      ν (cyl M (fun i => w (M - 1 - i))) := by
  show (ν.map (revMap L)) (shiftSeq ⁻¹' cyl M w) = _
  rw [Measure.map_apply (measurable_revMap L) (measurable_shift (measurableSet_cyl M w)),
    ← window ν hν (L - 1 - M) M w]
  congr 1
  ext ω
  simp only [cyl, Set.mem_preimage, Set.mem_setOf_eq, revMap, shiftSeq]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [ite_eq_left (by omega), show L - 1 - (i + 1) = L - 1 - M + (M - 1 - i) by omega]

/-! ## Values at accumulation points -/

/-- The measure of a clopen set is continuous in the weak topology on probability measures (the boundary is empty; a copy from `R3/R5N/U_BR3.lean`). -/
lemma continuous_apply_clopen {m : ℕ} {E : Set (ℕ → Fin m)} (hE : IsClopen E) :
    Continuous (fun μ : ProbabilityMeasure (ℕ → Fin m) => μ E) := by
  rw [continuous_iff_continuousAt]
  intro μ
  have hfr : μ (frontier E) = 0 := by
    rw [isClopen_iff_frontier_eq_empty.mp hE]
    simp
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto tendsto_id hfr

/-- The same with the values of `Measure` (in $[0, \infty]$). -/
lemma continuous_measure_clopen {m : ℕ} {E : Set (ℕ → Fin m)} (hE : IsClopen E) :
    Continuous (fun μ : ProbabilityMeasure (ℕ → Fin m) => (μ : Measure (ℕ → Fin m)) E) := by
  have h : (fun μ : ProbabilityMeasure (ℕ → Fin m) => (μ : Measure (ℕ → Fin m)) E) =
      fun μ => ((μ E : NNReal) : ENNReal) := by
    funext μ
    exact (ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure μ E).symm
  rw [h]
  exact ENNReal.continuous_coe.comp (continuous_apply_clopen hE)

/-- If the values of a sequence on a clopen set are eventually constant, the value at an accumulation point is that constant. -/
lemma clusterPt_value {m : ℕ} {E : Set (ℕ → Fin m)} (hE : IsClopen E)
    {ρ : ProbabilityMeasure (ℕ → Fin m)} {μs : ℕ → ProbabilityMeasure (ℕ → Fin m)}
    (hρ : MapClusterPt ρ atTop μs) {c : ENNReal}
    (hc : ∀ᶠ L in atTop, ((μs L : ProbabilityMeasure (ℕ → Fin m)) : Measure (ℕ → Fin m)) E = c) :
    (ρ : Measure (ℕ → Fin m)) E = c := by
  have h1 : MapClusterPt ((ρ : Measure (ℕ → Fin m)) E) atTop
      ((fun μ : ProbabilityMeasure (ℕ → Fin m) => (μ : Measure (ℕ → Fin m)) E) ∘ μs) :=
    hρ.continuousAt_comp (continuous_measure_clopen hE).continuousAt
  have h2 : Tendsto ((fun μ : ProbabilityMeasure (ℕ → Fin m) => (μ : Measure (ℕ → Fin m)) E) ∘ μs)
      atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (hc.mono fun L h => h.symm)
  have h3 : ClusterPt ((ρ : Measure (ℕ → Fin m)) E) (𝓝 c) := ClusterPt.mono h1 h2
  exact t2_iff_nhds.mp inferInstance h3.neBot

/-! ## Finite measures agreeing on cylinders are equal -/

lemma ext_cyl {n : ℕ} (μ μ' : Measure (ℕ → Fin n)) [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (h : ∀ L w, μ (cyl L w) = μ' (cyl L w)) : μ = μ' := by
  have hrange : ∀ L : ℕ, μ.map (Finset.range L).restrict = μ'.map (Finset.range L).restrict := by
    intro L
    rw [Measure.ext_iff_singleton]
    intro v
    have hm : Measurable ((Finset.range L).restrict : (ℕ → Fin n) → (Finset.range L → Fin n)) :=
      Finset.measurable_restrict _
    rw [Measure.map_apply hm (measurableSet_singleton v), Measure.map_apply hm (measurableSet_singleton v)]
    rcases Set.eq_empty_or_nonempty ((Finset.range L).restrict ⁻¹' {v} : Set (ℕ → Fin n)) with he | ⟨ω₀, hω₀⟩
    · rw [he, measure_empty, measure_empty]
    · have hs : ((Finset.range L).restrict ⁻¹' {v} : Set (ℕ → Fin n)) = cyl L ω₀ := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω₀
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, cyl, Set.mem_setOf_eq]
        constructor
        · intro hω i hi
          have := congrFun (hω.trans hω₀.symm) ⟨i, Finset.mem_range.2 hi⟩
          simpa [Finset.restrict] using this
        · intro hω
          rw [← hω₀]
          funext j
          simp only [Finset.restrict]
          exact hω j (Finset.mem_range.1 j.2)
      rw [hs, h]
  have hP : ∀ I : Finset ℕ, IsFiniteMeasure (μ.map I.restrict) := fun I => inferInstance
  refine IsProjectiveLimit.unique (P := fun I => μ.map I.restrict) (fun I => rfl) (fun I => ?_)
  have hsub : I ⊆ Finset.range (I.sup id + 1) := by
    intro i hi
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  show μ'.map I.restrict = μ.map I.restrict
  rw [← Finset.restrict₂_comp_restrict hsub,
    ← Measure.map_map (Finset.measurable_restrict₂ hsub) (Finset.measurable_restrict _),
    ← Measure.map_map (Finset.measurable_restrict₂ hsub) (Finset.measurable_restrict _), hrange]

end UREV1

/-- An invariant probability measure has a time-reversed invariant probability measure (by the consistency
of the cylinder weights and an extension by compactness of the product space of finitely many letters). -/
theorem rev_exists {n : ℕ} (ν : Measure (ℕ → Fin n)) [IsProbabilityMeasure ν] (hν : MeasurePreserving shiftSeq ν ν) :
    ∃ ρ : Measure (ℕ → Fin n), IsProbabilityMeasure ρ ∧ MeasurePreserving shiftSeq ρ ρ ∧ IsRev ν ρ := by
  obtain ⟨ρ, hρ⟩ := exists_clusterPt_of_compactSpace (Filter.map (UREV1.approx ν) atTop)
  have hcyl : ∀ (M : ℕ) (w : ℕ → Fin n), (ρ : Measure (ℕ → Fin n)) (UREV1.cyl M w) =
      ν (UREV1.cyl M (fun i => w (M - 1 - i))) := by
    intro M w
    refine UREV1.clusterPt_value (UREV1.isClopen_cyl M w) hρ ?_
    filter_upwards [eventually_ge_atTop M] with L hL
    exact UREV1.approx_cyl ν hν hL w
  have hsh : ∀ (M : ℕ) (w : ℕ → Fin n), (ρ : Measure (ℕ → Fin n)) (shiftSeq ⁻¹' UREV1.cyl M w) =
      ν (UREV1.cyl M (fun i => w (M - 1 - i))) := by
    intro M w
    refine UREV1.clusterPt_value ((UREV1.isClopen_cyl M w).preimage UREV1.continuous_shift) hρ ?_
    filter_upwards [eventually_ge_atTop (M + 1)] with L hL
    exact UREV1.approx_shift_cyl ν hν hL w
  refine ⟨ρ, inferInstance, ⟨UREV1.measurable_shift, ?_⟩, ?_⟩
  · apply UREV1.ext_cyl
    intro L w
    rw [Measure.map_apply UREV1.measurable_shift (UREV1.measurableSet_cyl L w), hsh, hcyl]
  · intro L w
    exact hcyl L w

end Collatz.Buchi.R3.R5E
