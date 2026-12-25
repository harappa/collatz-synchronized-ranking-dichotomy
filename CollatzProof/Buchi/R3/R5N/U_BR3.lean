/-
Implementation of module `U_BR3` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
Proves the two declarations listed below, without `sorry`.

* `isClosed_freqSet`: the set of frequencies of the measure form, `R5E.FreqSet G`, is closed (compactness of Krylov–Bogolyubov type).
  Route: the sequence space $\Omega = \mathbb N \to \mathrm{Fin}\,m$ is a compact metrizable space, and the space of probability measures
  `ProbabilityMeasure Ω` is compact (Mathlib's `Prokhorov.lean`). The set of invariant probability measures on $\Sigma_g$ is closed (pushforward
  by the shift is continuous; $\Sigma_g = \bigcap_n C_n$ with each $C_n$ (the sequences whose prefix of length $n$ is in the language) open and
  closed, so $\mu \mapsto \mu(C_n)$ is continuous), hence compact. The frequency map $\mu \mapsto (\mu[s])_s$ is continuous (the cylinders $[s]$ are
  open and closed), and `FreqSet` is the continuous image of a compact set, hence compact and closed. No argument extracting subsequences is used.
* `freqSet_bridge`: `FreqSet ⊆ FreqSetC` (`U_BR1`), `FreqSetC ⊆ cl conv φ(P')` (`U_N1`) `⊆ cl FreqSet` (`U_BR2`) `= FreqSet` (above).
  `USet = phiLin '' FreqSet` (`U_BR1`).
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import Mathlib.MeasureTheory.Measure.Prokhorov
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_FREQ
import CollatzProof.Buchi.R3.R5N.U_N1
import CollatzProof.Buchi.R3.R5N.U_BR1
import CollatzProof.Buchi.R3.R5N.U_BR2

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UBR3

/-- The set $C_n$ of sequences whose prefix of length $n$ is a prefix of the path of some positive integer ($\Sigma_g = \bigcap_nC_n$). -/
def headSet {p K M' : ℕ} (G : P2Map p K M') (n : ℕ) : Set (ℕ → Fin (p ^ K * M')) :=
  {ω | ∃ x, 1 ≤ x ∧ ∀ l < n, R5E.orb G x l = ω l}

lemma sigmaSet_eq_iInter {p K M' : ℕ} (G : P2Map p K M') :
    R5E.SigmaSet G = ⋂ n, headSet G n := by
  ext ω
  simp only [R5E.SigmaSet, R5E.InSigma, headSet, Set.mem_setOf_eq, Set.mem_iInter]

lemma continuous_restrict {m : ℕ} (n : ℕ) :
    Continuous (fun ω : ℕ → Fin m => fun l : Fin n => ω l) :=
  continuous_pi fun l => continuous_apply (l : ℕ)

lemma isClopen_headSet {p K M' : ℕ} (G : P2Map p K M') (n : ℕ) : IsClopen (headSet G n) := by
  have h : headSet G n = (fun ω : ℕ → Fin (p ^ K * M') => fun l : Fin n => ω l) ⁻¹'
      {v | ∃ x, 1 ≤ x ∧ ∀ l : Fin n, R5E.orb G x l = v l} := by
    ext ω
    simp only [headSet, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, fun l => h l l.2⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, fun l hl => h ⟨l, hl⟩⟩
  rw [h]
  exact (isClopen_discrete _).preimage (continuous_restrict n)

lemma isClopen_cyl0 {m : ℕ} (s : Fin m) : IsClopen {ω : ℕ → Fin m | ω 0 = s} :=
  (isClopen_discrete ({s} : Set (Fin m))).preimage (continuous_apply 0)

lemma continuous_shift {m : ℕ} : Continuous (R5E.shiftSeq : (ℕ → Fin m) → ℕ → Fin m) :=
  continuous_pi fun n => continuous_apply (n + 1)

lemma measurable_shift {m : ℕ} : Measurable (R5E.shiftSeq : (ℕ → Fin m) → ℕ → Fin m) :=
  continuous_shift.measurable

/-- The measure of an open and closed set is continuous in the weak topology of probability measures (the boundary is empty). -/
lemma continuous_apply_clopen {m : ℕ} {E : Set (ℕ → Fin m)} (hE : IsClopen E) :
    Continuous (fun μ : ProbabilityMeasure (ℕ → Fin m) => μ E) := by
  rw [continuous_iff_continuousAt]
  intro μ
  have hfr : μ (frontier E) = 0 := by
    rw [isClopen_iff_frontier_eq_empty.mp hE]
    simp
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto tendsto_id hfr

/-- The set of `IsInvOn`, written with probability measures. -/
def invSet {p K M' : ℕ} (G : P2Map p K M') : Set (ProbabilityMeasure (ℕ → Fin (p ^ K * M'))) :=
  {μ | R5E.IsInvOn G (μ : Measure (ℕ → Fin (p ^ K * M')))}

lemma apply_eq_one_iff {m : ℕ} (μ : ProbabilityMeasure (ℕ → Fin m)) (E : Set (ℕ → Fin m)) :
    μ E = 1 ↔ (μ : Measure (ℕ → Fin m)) E = 1 := by
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact ENNReal.coe_eq_one.symm

lemma invSet_eq {p K M' : ℕ} (G : P2Map p K M') :
    invSet G = {μ | μ.map R5E.shiftSeq = μ} ∩ ⋂ n, {μ | μ (headSet G n) = 1} := by
  ext μ
  simp only [invSet, R5E.IsInvOn, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  have hprob : IsProbabilityMeasure (μ : Measure (ℕ → Fin (p ^ K * M'))) := inferInstance
  have hmap : μ.map R5E.shiftSeq = μ ↔
      MeasurePreserving R5E.shiftSeq (μ : Measure (ℕ → Fin (p ^ K * M')))
        (μ : Measure (ℕ → Fin (p ^ K * M'))) := by
    constructor
    · intro h
      refine ⟨measurable_shift, ?_⟩
      have := congrArg (fun ν : ProbabilityMeasure (ℕ → Fin (p ^ K * M')) =>
        (ν : Measure (ℕ → Fin (p ^ K * M')))) h
      simpa using this
    · intro h
      apply ProbabilityMeasure.toMeasure_injective
      simpa using h.map_eq
  have hsig : (μ : Measure (ℕ → Fin (p ^ K * M'))) (R5E.SigmaSet G)ᶜ = 0 ↔
      ∀ n, μ (headSet G n) = 1 := by
    constructor
    · intro h n
      rw [apply_eq_one_iff]
      have hmeas : MeasurableSet (headSet G n) := (isClopen_headSet G n).isClosed.measurableSet
      rw [← prob_compl_eq_zero_iff hmeas]
      refine measure_mono_null ?_ h
      apply Set.compl_subset_compl.mpr
      rw [sigmaSet_eq_iInter]
      exact Set.iInter_subset _ n
    · intro h
      rw [sigmaSet_eq_iInter, Set.compl_iInter]
      refine measure_iUnion_null fun n => ?_
      have hmeas : MeasurableSet (headSet G n) := (isClopen_headSet G n).isClosed.measurableSet
      rw [prob_compl_eq_zero_iff hmeas, ← apply_eq_one_iff]
      exact h n
  rw [hmap, hsig]
  exact ⟨fun h => h.2, fun h => ⟨hprob, h⟩⟩

lemma isClosed_invSet {p K M' : ℕ} (G : P2Map p K M') : IsClosed (invSet G) := by
  rw [invSet_eq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_eq (ProbabilityMeasure.continuous_map continuous_shift) continuous_id
  · exact isClosed_iInter fun n =>
      isClosed_eq (continuous_apply_clopen (isClopen_headSet G n)) continuous_const

/-- The frequency map $\mu \mapsto (\mu[s])_s$ is continuous. -/
lemma continuous_freq {m : ℕ} :
    Continuous (fun μ : ProbabilityMeasure (ℕ → Fin m) =>
      R5E.freq (μ : Measure (ℕ → Fin m))) := by
  refine continuous_pi fun s => ?_
  have h : (fun μ : ProbabilityMeasure (ℕ → Fin m) => R5E.freq (μ : Measure (ℕ → Fin m)) s) =
      fun μ => ((μ {ω : ℕ → Fin m | ω 0 = s} : NNReal) : ℝ) := rfl
  rw [h]
  exact NNReal.continuous_coe.comp (continuous_apply_clopen (isClopen_cyl0 s))

lemma freqSet_eq_image {p K M' : ℕ} (G : P2Map p K M') :
    R5E.FreqSet G = (fun μ : ProbabilityMeasure (ℕ → Fin (p ^ K * M')) =>
      R5E.freq (μ : Measure (ℕ → Fin (p ^ K * M')))) '' invSet G := by
  ext φ
  constructor
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨⟨ν, hν.1⟩, hν, rfl⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨_, hμ, rfl⟩

end UBR3

theorem isClosed_freqSet {p K M' : ℕ} (G : P2Map p K M') : IsClosed (R5E.FreqSet G) := by
  rw [UBR3.freqSet_eq_image]
  exact ((UBR3.isClosed_invSet G).isCompact.image UBR3.continuous_freq).isClosed

theorem freqSet_bridge : freqSet_bridge_stmt := by
  intro p K M' G
  have h1 : R5E.FreqSet G = FreqSetC G := by
    apply Set.Subset.antisymm (freqSet_subset_freqSetC G)
    calc FreqSetC G ⊆ closure (convexHull ℝ (PerFreq G)) := freqSetC_subset_closure G
      _ ⊆ closure (R5E.FreqSet G) := closure_mono (convexHull_perFreq_subset_freqSet G)
      _ = R5E.FreqSet G := (isClosed_freqSet G).closure_eq
  refine ⟨h1, ?_⟩
  rw [uSet_eq_image, h1]
  rfl

end Collatz.Buchi.R3.R5N
