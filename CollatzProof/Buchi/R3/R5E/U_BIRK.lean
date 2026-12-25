/-
The module `U_BIRK` of `R3/R5E`.

Birkhoff (ergodic, indicator of a measurable set). Route: apply `birkhoff_upper` of `U_BUP.lean` to $B$ and $B^c$
with $\varepsilon = 1/(n+1)$ ($n \in \mathbb N$, countably many). For $L \ge 1$ the proportions of $B$ and $B^c$ sum to 1, and
$\mu(B^c) = 1 - \mu(B)$, so the proportion stays eventually in $[\mu(B) - 1/(n+1),\ \mu(B) + 1/(n+1)]$.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_BUP

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UBIRK

/-- For $L \ge 1$, the proportion of times in $B$ and the proportion of times in $B^c$ sum to 1. -/
lemma dens_add_dens_compl {X : Type*} (T : X → X) (B : Set X) (x : X) (L : ℕ) (hL : 1 ≤ L) :
    dens (fun l => T^[l] x ∈ B) L + dens (fun l => T^[l] x ∈ Bᶜ) L = 1 := by
  classical
  unfold dens
  have hLpos : (L : ℝ) ≠ 0 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    exact ne_of_gt this
  rw [← add_div, div_eq_one_iff_eq hLpos]
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.range L)
    (fun l => T^[l] x ∈ B)
  rw [Finset.card_range] at hcard
  norm_cast
  convert hcard using 2
  congr 1
  ext l
  simp only [Finset.mem_filter, Set.mem_compl_iff]

end UBIRK

open UBIRK in
/-- Birkhoff (ergodic, indicator of a measurable set): at almost every point, the proportion of times in $B$ converges to $\mu(B)$. -/
theorem birkhoff_freq {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (hT : Ergodic T μ) (B : Set X) (hB : MeasurableSet B) :
    ∀ᵐ x ∂μ, Tendsto (fun L => dens (fun l => T^[l] x ∈ B) L) atTop (𝓝 (μ B).toReal) := by
  have hup : ∀ n : ℕ, ∀ᵐ x ∂μ, ∀ᶠ L in atTop,
      dens (fun l => T^[l] x ∈ B) L ≤ (μ B).toReal + 1 / ((n : ℝ) + 1) :=
    fun n => birkhoff_upper μ T hT B hB _ (by positivity)
  have hlo : ∀ n : ℕ, ∀ᵐ x ∂μ, ∀ᶠ L in atTop,
      dens (fun l => T^[l] x ∈ Bᶜ) L ≤ (μ Bᶜ).toReal + 1 / ((n : ℝ) + 1) :=
    fun n => birkhoff_upper μ T hT Bᶜ hB.compl _ (by positivity)
  rw [← ae_all_iff] at hup hlo
  have hμc : (μ Bᶜ).toReal = 1 - (μ B).toReal := by
    have := probReal_compl_eq_one_sub (μ := μ) hB
    simpa [measureReal_def] using this
  filter_upwards [hup, hlo] with x hx1 hx2
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨L1, h1⟩ := eventually_atTop.1 (hx1 n)
  obtain ⟨L2, h2⟩ := eventually_atTop.1 (hx2 n)
  refine ⟨max (max L1 L2) 1, fun L hL => ?_⟩
  have hL1 : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL2 : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL3 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have e1 := h1 L hL1
  have e2 := h2 L hL2
  have e3 := dens_add_dens_compl T B x L hL3
  rw [hμc] at e2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Collatz.Buchi.R3.R5E
