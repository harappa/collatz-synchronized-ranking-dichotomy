/-
Implementation of module `U_BR1` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
The easy direction of the bridge: the frequency of a measure lies in the combinatorial set of frequencies (`freq_mem_freqSetC`), a restatement of
$\mathcal U$ (`uSet_eq_image`, `uSet_subset_uSetC`), and integrals of functions determined by $\omega_0$ alone (`integral_fval`, `integral_iota`).

Route: the cylinder of length $L$, $[u] = \{\omega \mid \forall i < L,\ \omega_i = u_i\}$, is measurable. By invariance
$\nu(\{\omega_i = s\}) = \nu(\{\omega_0 = s\})$, hence $\nu([s]) = L^{-1}\sum_{i<L}\nu(\{\omega_i = s\}) = \sum_u\nu([u])\varphi_s(u)$. If $\nu([u]) > 0$,
then $[u]$ meets $\Sigma_g$ ($\nu(\Sigma_g^c) = 0$), and $u$ is a word of the language. The integral is a sum split by the value of $\omega_0$.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_FREQ

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UBR1

/-- The set $\{\omega \mid \omega_i = s\}$ of the letter at position $i$ is measurable. -/
theorem measurableSet_coord {m : ℕ} (i : ℕ) (s : Fin m) :
    MeasurableSet {ω : ℕ → Fin m | ω i = s} := by
  have h := (measurable_pi_apply i : Measurable fun f : ℕ → Fin m => f i) (measurableSet_singleton s)
  exact h

/-- $i$ left shifts shift the index by $i$. -/
theorem shiftSeq_iterate_apply {α : Type*} (i : ℕ) (ω : ℕ → α) (n : ℕ) :
    (R5E.shiftSeq^[i] ω) n = ω (n + i) := by
  induction i generalizing ω with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    show ω (n + i + 1) = ω (n + (i + 1))
    rw [Nat.add_assoc]

/-- Invariance: $\nu(\{\omega_i = s\}) = \nu(\{\omega_0 = s\})$. -/
theorem measure_coord_eq {m : ℕ} (ν : Measure (ℕ → Fin m)) (hS : MeasurePreserving R5E.shiftSeq ν ν)
    (i : ℕ) (s : Fin m) : ν {ω : ℕ → Fin m | ω i = s} = ν {ω : ℕ → Fin m | ω 0 = s} := by
  have hpre : {ω : ℕ → Fin m | ω i = s} = (R5E.shiftSeq^[i]) ⁻¹' {ω : ℕ → Fin m | ω 0 = s} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, shiftSeq_iterate_apply, Nat.zero_add]
  rw [hpre]
  exact (hS.iterate i).measure_preimage (measurableSet_coord 0 s).nullMeasurableSet

/-- The projection to the first $L$ letters. -/
def proj {m : ℕ} (L : ℕ) (ω : ℕ → Fin m) : Fin L → Fin m := fun i => ω i

theorem measurable_proj {m : ℕ} (L : ℕ) : Measurable (proj (m := m) L) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)

theorem measurableSet_cyl {m : ℕ} (L : ℕ) (u : Fin L → Fin m) :
    MeasurableSet (proj (m := m) L ⁻¹' {u}) :=
  (measurable_proj L) (measurableSet_singleton u)

/-- The number of letters $s$ in the word `List.ofFn u`. -/
theorem count_ofFn {m : ℕ} (L : ℕ) (u : Fin L → Fin m) (s : Fin m) :
    (List.ofFn u).count s = ∑ i, if u i = s then 1 else 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.sum_univ_succ]
    by_cases h : u 0 = s
    · simp [h, Nat.add_comm]
    · simp [h]

/-- The measures of the cylinders sum to 1 (probability measure). -/
theorem sum_cyl {m : ℕ} (ν : Measure (ℕ → Fin m)) [IsProbabilityMeasure ν] (L : ℕ) :
    ∑ u : Fin L → Fin m, (ν (proj L ⁻¹' {u})).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun u _ => measure_ne_top ν _),
    sum_measure_preimage_singleton Finset.univ (fun u _ => measurableSet_cyl L u)]
  simp

/-- The measure of the set of sequences with a given letter at time $i < L$ is the sum of the measures of the cylinders having that letter at time $i$. -/
theorem measure_coord_sum {m : ℕ} (ν : Measure (ℕ → Fin m)) [IsFiniteMeasure ν] (L : ℕ) (i : Fin L)
    (s : Fin m) :
    (ν {ω : ℕ → Fin m | ω i = s}).toReal =
      ∑ u : Fin L → Fin m, if u i = s then (ν (proj L ⁻¹' {u})).toReal else 0 := by
  rw [← Finset.sum_filter, ← ENNReal.toReal_sum (fun u _ => measure_ne_top ν _),
    sum_measure_preimage_singleton _ (fun u _ => measurableSet_cyl L u)]
  congr 2
  ext ω
  simp [proj]

/-- The word of a cylinder of positive measure is in the language. -/
theorem langLen_of_cyl {p K M' : ℕ} (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M')))
    (hν : R5E.IsInvOn G ν) (L : ℕ) (u : Fin L → Fin (p ^ K * M'))
    (hu : (ν (proj L ⁻¹' {u})).toReal ≠ 0) : List.ofFn u ∈ LangLen G L := by
  have hne : ν (proj L ⁻¹' {u}) ≠ 0 := fun h => hu (by rw [h]; rfl)
  have hex : ∃ ω, ω ∈ proj L ⁻¹' {u} ∧ ω ∈ R5E.SigmaSet G := by
    by_contra hcon
    apply hne
    refine measure_mono_null (fun ω hω => ?_) hν.2.2
    intro hωS
    exact hcon ⟨ω, hω, hωS⟩
  obtain ⟨ω, hωu, hωS⟩ := hex
  have hωu' : ∀ i : Fin L, ω i = u i := fun i => congrFun hωu i
  obtain ⟨x, hx1, hx⟩ := hωS L
  refine ⟨List.length_ofFn, x, hx1, ?_⟩
  rw [List.length_ofFn]
  unfold pathWord
  congr 1
  funext i
  rw [hx i i.isLt, hωu' i]

/-- A representation of one coordinate of the frequency by cylinders: $\nu([s]) = \sum_u\nu([u])\varphi_s(u)$ ($L \ge 1$). -/
theorem freq_eq_sum_cyl {m : ℕ} (ν : Measure (ℕ → Fin m)) [IsProbabilityMeasure ν]
    (hS : MeasurePreserving R5E.shiftSeq ν ν) (L : ℕ) (hL : 1 ≤ L) (s : Fin m) :
    R5E.freq ν s = ∑ u : Fin L → Fin m, (ν (proj L ⁻¹' {u})).toReal * wfreq (List.ofFn u) s := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  -- $L\,\nu([s]) = \sum_{i<L}\nu(\{\omega_i = s\})$
  have h1 : (L : ℝ) * R5E.freq ν s = ∑ i : Fin L, (ν {ω : ℕ → Fin m | ω i = s}).toReal := by
    have : ∀ i : Fin L, (ν {ω : ℕ → Fin m | ω i = s}).toReal = R5E.freq ν s := by
      intro i
      rw [measure_coord_eq ν hS (i : ℕ) s]
      rfl
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have h2 : ∑ i : Fin L, (ν {ω : ℕ → Fin m | ω i = s}).toReal =
      ∑ u : Fin L → Fin m, (ν (proj L ⁻¹' {u})).toReal * ((List.ofFn u).count s : ℝ) := by
    rw [Finset.sum_congr rfl (fun i _ => measure_coord_sum ν L i s), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [count_ofFn, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : u i = s <;> simp [h]
  have h3 : ∀ u : Fin L → Fin m, wfreq (List.ofFn u) s = ((List.ofFn u).count s : ℝ) / L := by
    intro u
    unfold wfreq
    rw [List.length_ofFn]
  rw [Finset.sum_congr rfl (fun u _ => by rw [h3 u])]
  have h4 : ∑ u : Fin L → Fin m, (ν (proj L ⁻¹' {u})).toReal * (((List.ofFn u).count s : ℝ) / L) =
      (∑ u : Fin L → Fin m, (ν (proj L ⁻¹' {u})).toReal * ((List.ofFn u).count s : ℝ)) / L := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  rw [h4, ← h2, ← h1]
  field_simp

/-- The integral of a function determined by $\omega_0$ alone: $\int g(\omega_0)\,d\nu = \sum_sg(s)\,\nu([s])$. -/
theorem integral_comp_zero {m : ℕ} (ν : Measure (ℕ → Fin m)) [IsFiniteMeasure ν] (g : Fin m → ℝ) :
    ∫ ω, g (ω 0) ∂ν = ∑ s, g s * R5E.freq ν s := by
  classical
  let e : Fin m → (ℕ → Fin m) → ℝ := fun s ω =>
    ({ω : ℕ → Fin m | ω 0 = s}.indicator (1 : (ℕ → Fin m) → ENNReal) ω).toReal
  have he : ∀ s ω, e s ω = if ω 0 = s then 1 else 0 := by
    intro s ω
    by_cases h : ω 0 = s
    · simp [e, h]
    · simp [e, h]
  have hpt : ∀ ω : ℕ → Fin m, g (ω 0) = ∑ s, g s * e s ω := by
    intro ω
    simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hmeas : ∀ s, AEMeasurable ({ω : ℕ → Fin m | ω 0 = s}.indicator (1 : (ℕ → Fin m) → ENNReal)) ν :=
    fun s => (measurable_one.indicator (measurableSet_coord 0 s)).aemeasurable
  have hlin : ∀ s, ∫⁻ ω, {ω : ℕ → Fin m | ω 0 = s}.indicator (1 : (ℕ → Fin m) → ENNReal) ω ∂ν =
      ν {ω : ℕ → Fin m | ω 0 = s} := fun s => lintegral_indicator_one (measurableSet_coord 0 s)
  have hint : ∀ s, ∫ ω, e s ω ∂ν = R5E.freq ν s := by
    intro s
    have hlt : ∀ᵐ ω ∂ν, {ω : ℕ → Fin m | ω 0 = s}.indicator (1 : (ℕ → Fin m) → ENNReal) ω < ⊤ := by
      refine Filter.Eventually.of_forall (fun ω => ?_)
      by_cases h : ω 0 = s
      · simp [h]
      · simp [h]
    show ∫ ω, ({ω : ℕ → Fin m | ω 0 = s}.indicator (1 : (ℕ → Fin m) → ENNReal) ω).toReal ∂ν = _
    rw [integral_toReal (hmeas s) hlt, hlin s]
    rfl
  have hie : ∀ s, Integrable (e s) ν := by
    intro s
    refine integrable_toReal_of_lintegral_ne_top (hmeas s) ?_
    rw [hlin s]
    exact measure_ne_top ν _
  calc ∫ ω, g (ω 0) ∂ν = ∫ ω, ∑ s, g s * e s ω ∂ν := by
        congr 1
        funext ω
        exact hpt ω
    _ = ∑ s, ∫ ω, g s * e s ω ∂ν :=
        integral_finsetSum _ (fun s _ => (hie s).const_mul (g s))
    _ = ∑ s, g s * R5E.freq ν s := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [integral_const_mul, hint s]

end UBR1

open UBR1 in
theorem freq_mem_freqSetC {p K M' : ℕ} (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M')))
    (hν : R5E.IsInvOn G ν) : R5E.freq ν ∈ FreqSetC G := by
  classical
  have : IsProbabilityMeasure ν := hν.1
  unfold FreqSetC
  simp only [Set.mem_iInter]
  intro L hL
  set w : (Fin L → Fin (p ^ K * M')) → ℝ := fun u => (ν (proj L ⁻¹' {u})).toReal with hw
  set z : (Fin L → Fin (p ^ K * M')) → Fin (p ^ K * M') → ℝ := fun u => wfreq (List.ofFn u) with hz
  have hfreq : R5E.freq ν = ∑ u, w u • z u := by
    funext s
    rw [freq_eq_sum_cyl ν hν.2.1 L hL s, Finset.sum_apply]
    rfl
  have hsum : ∑ u ∈ Finset.univ.filter (fun u => w u ≠ 0), w u = 1 := by
    rw [Finset.sum_filter_ne_zero]
    exact sum_cyl ν L
  have hsum' : ∑ u ∈ Finset.univ.filter (fun u => w u ≠ 0), w u • z u = ∑ u, w u • z u := by
    refine Finset.sum_filter_of_ne (fun u _ hu => ?_)
    intro h0
    apply hu
    rw [h0, zero_smul]
  rw [hfreq, ← hsum']
  refine Convex.sum_mem (convex_convexHull ℝ _) (fun u _ => ENNReal.toReal_nonneg) hsum (fun u hu => ?_)
  have hu' : w u ≠ 0 := (Finset.mem_filter.mp hu).2
  exact subset_convexHull ℝ _ ⟨List.ofFn u, langLen_of_cyl G ν hν L u hu', rfl⟩

theorem freqSet_subset_freqSetC {p K M' : ℕ} (G : P2Map p K M') : R5E.FreqSet G ⊆ FreqSetC G := by
  rintro x ⟨ν, hν, rfl⟩
  exact freq_mem_freqSetC G ν hν

theorem uSet_eq_image {p K M' : ℕ} (G : P2Map p K M') : R5E.USet G = phiLin G '' R5E.FreqSet G := by
  ext u
  constructor
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨R5E.freq ν, ⟨ν, hν, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨ν, hν, rfl⟩, rfl⟩
    exact ⟨ν, hν, rfl⟩

theorem uSet_subset_uSetC {p K M' : ℕ} (G : P2Map p K M') : R5E.USet G ⊆ USetC G := by
  rw [uSet_eq_image]
  exact Set.image_mono (freqSet_subset_freqSetC G)

open UBR1 in
theorem integral_fval {p K M' : ℕ} (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M')))
    (hν : R5E.IsInvOn G ν) : ∫ ω, R5E.fval G ω ∂ν = dotR (fvec G) (R5E.freq ν) := by
  have : IsProbabilityMeasure ν := hν.1
  exact integral_comp_zero ν (fvec G)

open UBR1 in
theorem integral_iota {p K M' : ℕ} (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M')))
    (hν : R5E.IsInvOn G ν) : ∫ ω, (G.iota (ω 0) : ℝ) ∂ν = dotR (iotaVec G) (R5E.freq ν) := by
  have : IsProbabilityMeasure ν := hν.1
  exact integral_comp_zero ν (iotaVec G)

end Collatz.Buchi.R3.R5N
