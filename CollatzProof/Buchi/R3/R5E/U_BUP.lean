/-
The module `U_BUP` of `R3/R5E`.

The upper half of Birkhoff (ergodic, indicator of a measurable set). Route (standard, from the maximal ergodic inequality):
put $\phi := 1_B - (\mu(B) + \varepsilon/2)$ and $F := \{x \mid \sup_N S_N\phi(x) = +\infty\}$.
Since $\phi$ is bounded, $T^{-1}F = F$ ($S_{N+1}\phi(x) = \phi(x) + S_N\phi(Tx)$), and $F$ is measurable. By ergodicity
$\mu(F) = 0$ or $\mu(F^c) = 0$. In the latter case $\{\exists N,\ S_N\phi > 0\} \supseteq F$ also has measure 1, and the maximal ergodic inequality
(`maximal_ergodic` of `U_GAR.lean`) gives $0 \le \int\phi\,d\mu = -\varepsilon/2$, a contradiction. Hence $\mu(F) = 0$, and
at points outside $F$, $S_N\phi \le M$ (independent of $N$) gives $\#\{l < L \mid T^lx \in B\} \le (\mu(B) + \varepsilon/2)L + M$,
so for $L \ge 2M/\varepsilon$ the proportion is at most $\mu(B) + \varepsilon$.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_GAR

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UBUP

/-- One-step decomposition of the sum: $S_{N+1}\phi(x) = \phi(x) + S_N\phi(Tx)$. -/
lemma sum_succ_shift {X : Type*} (T : X → X) (φ : X → ℝ) (N : ℕ) (x : X) :
    ∑ j ∈ Finset.range (N + 1), φ (T^[j] x) = φ x + ∑ j ∈ Finset.range N, φ (T^[j] (T x)) := by
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
  ring

/-- The set of points where the sum $S_N\phi$ is not bounded above. -/
def Unb {X : Type*} (T : X → X) (φ : X → ℝ) : Set X :=
  {x | ∀ M : ℕ, ∃ N, (M : ℝ) < ∑ j ∈ Finset.range N, φ (T^[j] x)}

/-- If $\phi$ is bounded, `Unb` is exactly invariant under $T$ (as a preimage). -/
lemma preimage_unb {X : Type*} (T : X → X) (φ : X → ℝ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) :
    T ⁻¹' Unb T φ = Unb T φ := by
  ext x
  simp only [Set.mem_preimage, Unb, Set.mem_setOf_eq]
  have hcC : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  constructor
  · intro h M
    obtain ⟨N, hN⟩ := h (M + ⌈C⌉₊)
    refine ⟨N + 1, ?_⟩
    rw [sum_succ_shift]
    have h1 := (abs_le.1 (hC x)).1
    push_cast at hN
    linarith
  · intro h M
    obtain ⟨N, hN⟩ := h (M + ⌈C⌉₊)
    cases N with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty] at hN
      exact absurd hN (not_lt.2 (Nat.cast_nonneg _))
    | succ N =>
      refine ⟨N, ?_⟩
      rw [sum_succ_shift] at hN
      have h1 := (abs_le.1 (hC x)).2
      push_cast at hN
      linarith

/-- `Unb` is measurable. -/
lemma measurableSet_unb {X : Type*} [MeasurableSpace X] (T : X → X) (φ : X → ℝ)
    (hT : Measurable T) (hφ : Measurable φ) : MeasurableSet (Unb T φ) := by
  have hEq : Unb T φ = ⋂ M : ℕ, ⋃ N : ℕ, {x | (M : ℝ) < ∑ j ∈ Finset.range N, φ (T^[j] x)} := by
    ext x
    simp [Unb]
  rw [hEq]
  refine MeasurableSet.iInter fun M => MeasurableSet.iUnion fun N => ?_
  exact measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun j _ => hφ.comp (hT.iterate j))

/-- Integral of an indicator: $\int 1_B\,d\mu = \mu(B)$. -/
lemma integral_indicator_one' {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : Set X)
    (hB : MeasurableSet B) : ∫ x, B.indicator (1 : X → ℝ) x ∂μ = (μ B).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => B.indicator (1 : X → ℝ) x)
    (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    ((measurable_one.indicator hB).aestronglyMeasurable)]
  congr 1
  rw [← lintegral_indicator_one hB]
  congr 1
  ext x
  by_cases hx : x ∈ B <;> simp [hx]

open Classical in
/-- The sum of indicators is the number of times in the set. -/
lemma sum_indicator_eq_card {X : Type*} (T : X → X) (B : Set X) (x : X) (N : ℕ) :
    ∑ j ∈ Finset.range N, B.indicator (1 : X → ℝ) (T^[j] x)
      = (((Finset.range N).filter (fun l => T^[l] x ∈ B)).card : ℝ) := by
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : T^[j] x ∈ B <;> simp [hj]

end UBUP

open UBUP in
/-- The upper half of Birkhoff (ergodic): at almost every point, the limsup of the proportion of times in $B$ is at most $\mu(B)$. -/
theorem birkhoff_upper {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (hT : Ergodic T μ) (B : Set X) (hB : MeasurableSet B) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ᶠ L in atTop, dens (fun l => T^[l] x ∈ B) L ≤ (μ B).toReal + ε := by
  classical
  set c : ℝ := (μ B).toReal + ε / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set φ : X → ℝ := fun x => B.indicator (1 : X → ℝ) x - c with hφdef
  have hTm : Measurable T := hT.toMeasurePreserving.measurable
  have hφm : Measurable φ := (measurable_one.indicator hB).sub measurable_const
  have hφC : ∀ x, |φ x| ≤ 1 + c := by
    intro x
    have h0 : 0 ≤ B.indicator (1 : X → ℝ) x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have h1 : B.indicator (1 : X → ℝ) x ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le_one) x
    rw [abs_le]
    constructor <;> simp only [hφdef] <;> linarith
  have hU := hT.toPreErgodic.measure_self_or_compl_eq_zero
    (measurableSet_unb T φ hTm hφm) (preimage_unb T φ (1 + c) hφC)
  have hU0 : μ (Unb T φ) = 0 := by
    rcases hU with h | h
    · exact h
    · exfalso
      have hmax := maximal_ergodic μ T hT.toMeasurePreserving φ hφm (1 + c) hφC
      have hsub : Unb T φ ⊆ {x | ∃ N, 0 < ∑ j ∈ Finset.range N, φ (T^[j] x)} := by
        intro x hx
        obtain ⟨N, hN⟩ := hx 0
        exact ⟨N, by simpa using hN⟩
      have hGae : ∀ᵐ x ∂μ, x ∈ {x | ∃ N, 0 < ∑ j ∈ Finset.range N, φ (T^[j] x)} := by
        rw [ae_iff]
        exact measure_mono_null (fun x hx hxU => hx (hsub hxU)) h
      rw [Measure.restrict_eq_self_of_ae_mem hGae] at hmax
      have hint1 : Integrable (fun x => B.indicator (1 : X → ℝ) x) μ :=
        Integrable.of_mem_Icc 0 1 (measurable_one.indicator hB).aemeasurable
          (Eventually.of_forall fun x =>
            ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) x,
              Set.indicator_le_self' (fun _ _ => zero_le_one) x⟩)
      have hint : ∫ x, φ x ∂μ = -(ε / 2) := by
        simp only [hφdef]
        rw [integral_sub hint1 (integrable_const c), integral_indicator_one' μ B hB,
          integral_const]
        simp [hc]
      linarith
  have hae : ∀ᵐ x ∂μ, x ∉ Unb T φ := measure_eq_zero_iff_ae_notMem.1 hU0
  filter_upwards [hae] with x hx
  simp only [Unb, Set.mem_setOf_eq, not_forall, not_exists, not_lt] at hx
  obtain ⟨M, hM⟩ := hx
  rw [eventually_atTop]
  refine ⟨⌈2 * (M : ℝ) / ε⌉₊ + 1, fun L hL => ?_⟩
  have hsum := hM L
  have hcard : ∑ j ∈ Finset.range L, φ (T^[j] x)
      = (((Finset.range L).filter (fun l => T^[l] x ∈ B)).card : ℝ) - c * L := by
    simp only [hφdef]
    rw [Finset.sum_sub_distrib, sum_indicator_eq_card, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  rw [hcard] at hsum
  have hLpos : (0 : ℝ) < L := by
    have : 1 ≤ L := le_trans (Nat.le_add_left 1 _) hL
    exact_mod_cast this
  have hL' : 2 * (M : ℝ) / ε ≤ L := by
    have h1 : 2 * (M : ℝ) / ε ≤ (⌈2 * (M : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 * (M : ℝ) / ε⌉₊ : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast le_trans (Nat.le_add_right _ 1) hL
    linarith
  have hML : (M : ℝ) ≤ ε / 2 * L := by
    rw [div_le_iff₀ hε] at hL'
    linarith
  unfold dens
  rw [div_le_iff₀ hLpos]
  have : (((Finset.range L).filter (fun l => T^[l] x ∈ B)).card : ℝ) ≤ c * L + M := by linarith
  calc (((Finset.range L).filter (fun l => T^[l] x ∈ B)).card : ℝ) ≤ c * L + M := this
    _ ≤ ((μ B).toReal + ε) * L := by rw [hc]; nlinarith

end Collatz.Buchi.R3.R5E
