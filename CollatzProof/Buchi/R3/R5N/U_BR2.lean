/-
Implementation of module `U_BR2` (periodic measures) for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
Proves the declarations leaving no unproved marker.

* `perMeasure`: the cyclic measure of a periodic word $W$ ($W^\infty \in \Sigma_g$),
  $\nu_W := \lvert W\rvert^{-1}\sum_{j<\lvert W\rvert}\delta_{S^jW^\infty}$, is an invariant probability measure on $\Sigma_g$ with frequency $\varphi(W)$.
* `convex_freqSet`: convex combinations of invariant probability measures (coefficients `ENNReal.ofReal`).
* `convexHull_perFreq_subset_freqSet`, `uSetC_subset_closure_uSet`, `uSet_eq_uSetC_of_closed`: the two items above, together with
  `freqSetC_subset_closure` of module `U_N1`, `uSet_eq_image` and `uSet_subset_uSetC` of module `U_BR1`, and continuity of $\vec\phi$.
* `isErgMax_isMaxFreqC`: for $y \in \texttt{FreqSetC} \subseteq \overline{\mathrm{conv}}\,\varphi(P')$, $f \cdot y$ is at most
  $\sup_{W \in P'}f \cdot \varphi(W) = \sup_W\int f\,d\nu_W \le \int f\,d\nu$ (without Krylov–Bogolyubov).
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_FREQ
import CollatzProof.Buchi.R3.R5N.U_N1
import CollatzProof.Buchi.R3.R5N.U_N2
import CollatzProof.Buchi.R3.R5N.U_NF
import CollatzProof.Buchi.R3.R5N.U_BR1

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology
open scoped ENNReal

namespace UBR2

/-- The shift $S$ is measurable. -/
theorem measurable_shiftSeq {m : ℕ} : Measurable (R5E.shiftSeq : (ℕ → Fin m) → (ℕ → Fin m)) :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)

/-- $S^j\omega = (\omega_{i+j})_i$. -/
theorem iterate_shiftSeq {m : ℕ} (ω : ℕ → Fin m) (j : ℕ) :
    R5E.shiftSeq^[j] ω = fun i => ω (i + j) := by
  induction j generalizing ω with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    funext i
    exact congrArg ω (by omega : i + j + 1 = i + (j + 1))

/-- $\Sigma_g$ is closed under $S$ (the image of a positive integer is a positive integer). -/
theorem inSigma_shift {p K M' : ℕ} (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M'))
    (h : R5E.InSigma G ω) : R5E.InSigma G (R5E.shiftSeq ω) := by
  intro n
  obtain ⟨x, hx1, hx⟩ := h (n + 1)
  refine ⟨G.step x, G.iterate_pos x hx1 1, fun l hl => ?_⟩
  have := hx (l + 1) (by omega)
  simp only [R5E.orb, R5E.shiftSeq] at this ⊢
  rw [← this, Function.iterate_succ_apply]

theorem inSigma_iterate_shift {p K M' : ℕ} (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M'))
    (h : R5E.InSigma G ω) (j : ℕ) : R5E.InSigma G (R5E.shiftSeq^[j] ω) := by
  induction j generalizing ω with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (inSigma_shift G ω h)

theorem perSeq_add_length {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) (i : ℕ) :
    perSeq W hW (i + W.length) = perSeq W hW i := by
  simp only [perSeq, Nat.add_mod_right]

/-- $S^{\lvert W\rvert}W^\infty = W^\infty$. -/
theorem iterate_shift_perSeq_length {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) :
    R5E.shiftSeq^[W.length] (perSeq W hW) = perSeq W hW := by
  rw [iterate_shiftSeq]
  funext i
  exact perSeq_add_length W hW i

/-- A cyclic shift does not change a finite sum ($f(n) = f(0)$). -/
theorem sum_range_succ_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (h : f n = f 0) :
    ∑ j ∈ Finset.range n, f (j + 1) = ∑ j ∈ Finset.range n, f j := by
  cases n with
  | zero => simp
  | succ k =>
    have e1 : ∑ j ∈ Finset.range (k + 1), f (j + 1) = ∑ j ∈ Finset.range k, f (j + 1) + f (k + 1) :=
      Finset.sum_range_succ _ _
    have e2 : ∑ j ∈ Finset.range (k + 1), f j = ∑ j ∈ Finset.range k, f (j + 1) + f 0 :=
      Finset.sum_range_succ' _ _
    rw [e1, e2, h]

/-- The cyclic measure of a periodic word, $\nu_W = \lvert W\rvert^{-1}\sum_{j<\lvert W\rvert}\delta_{S^jW^\infty}$. -/
noncomputable def perMeas {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) : Measure (ℕ → Fin m) :=
  ((W.length : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range W.length, Measure.dirac (R5E.shiftSeq^[j] (perSeq W hW))

theorem perMeas_apply {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) (S : Set (ℕ → Fin m)) :
    perMeas W hW S =
      (W.length : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range W.length, S.indicator 1 (R5E.shiftSeq^[j] (perSeq W hW)) := by
  simp only [perMeas, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply,
    smul_eq_mul]

theorem length_ne_zero {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) : W.length ≠ 0 :=
  Nat.pos_iff_ne_zero.mp (List.length_pos_of_ne_nil hW)

theorem perMeas_prob {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) : IsProbabilityMeasure (perMeas W hW) := by
  constructor
  rw [perMeas_apply]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (length_ne_zero W hW)) (ENNReal.natCast_ne_top _)

theorem map_perMeas {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) :
    Measure.map R5E.shiftSeq (perMeas W hW) = perMeas W hW := by
  unfold perMeas
  rw [Measure.map_smul _ measurable_shiftSeq.aemeasurable,
    ← Measure.mapₗ_apply_of_measurable measurable_shiftSeq, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable measurable_shiftSeq, Measure.map_dirac' measurable_shiftSeq]
  congr 1
  have e : ∀ j, R5E.shiftSeq (R5E.shiftSeq^[j] (perSeq W hW)) = R5E.shiftSeq^[j + 1] (perSeq W hW) :=
    fun j => (Function.iterate_succ_apply' _ _ _).symm
  simp only [e]
  exact sum_range_succ_shift (fun j => Measure.dirac (R5E.shiftSeq^[j] (perSeq W hW))) _
    (by simp only [iterate_shift_perSeq_length, Function.iterate_zero, id])

theorem perMeas_compl {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ [])
    (hS : R5E.InSigma G (perSeq W hW)) : perMeas W hW (R5E.SigmaSet G)ᶜ = 0 := by
  rw [perMeas_apply]
  have h0 : ∀ j ∈ Finset.range W.length,
      (R5E.SigmaSet G)ᶜ.indicator 1 (R5E.shiftSeq^[j] (perSeq W hW)) = (0 : ℝ≥0∞) := by
    intro j _
    have hm : R5E.shiftSeq^[j] (perSeq W hW) ∈ R5E.SigmaSet G := inSigma_iterate_shift G _ hS j
    exact Set.indicator_of_notMem (fun h : _ ∈ (R5E.SigmaSet G)ᶜ => h hm) _
  rw [Finset.sum_eq_zero h0, mul_zero]

/-- $\lvert W\rvert\,\varphi_s(W) = \sum_{j<\lvert W\rvert}[W^\infty_j = s]$. -/
theorem sum_perSeq_eq {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) (g : Fin m → ℝ) :
    ∑ j ∈ Finset.range W.length, g (perSeq W hW j) = (W.map g).sum := by
  rw [Finset.sum_range]
  have e : ∀ i : Fin W.length, g (perSeq W hW i) = g W[(i : ℕ)] := by
    intro i
    simp only [perSeq, Nat.mod_eq_of_lt i.2]
  simp only [e]
  rw [← List.sum_ofFn]
  conv_rhs => rw [← List.ofFn_getElem (xs := W)]
  rw [List.map_ofFn]
  rfl

/-- The sum of the indicator of the letter $s$ is the number of occurrences of $s$ in $W$. -/
theorem sum_map_ite_eq_count {m : ℕ} (W : List (Fin m)) (s : Fin m) :
    (W.map (fun t => if t = s then (1 : ℝ) else 0)).sum = (W.count s : ℝ) := by
  induction W with
  | nil => simp
  | cons a W ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : a = s
    · simp [h, add_comm]
    · simp [h]

theorem freq_perMeas {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) : R5E.freq (perMeas W hW) = wfreq W := by
  funext s
  simp only [R5E.freq, perMeas_apply]
  have hn : (W.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (length_ne_zero W hW)
  have e : ∀ j, ({ω : ℕ → Fin m | ω 0 = s}.indicator (1 : (ℕ → Fin m) → ℝ≥0∞)
      (R5E.shiftSeq^[j] (perSeq W hW))) = if perSeq W hW j = s then 1 else 0 := by
    intro j
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, iterate_shiftSeq, zero_add]
  simp only [e]
  have hsum : (∑ j ∈ Finset.range W.length, (if perSeq W hW j = s then (1 : ℝ≥0∞) else 0)).toReal =
      ∑ j ∈ Finset.range W.length, (if perSeq W hW j = s then (1 : ℝ) else 0) := by
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · intro j _
      split_ifs <;> simp
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, hsum]
  have hg := sum_perSeq_eq W hW (fun t => if t = s then (1 : ℝ) else 0)
  rw [hg]
  rw [sum_map_ite_eq_count, inv_mul_eq_div]
  rfl

/-- The linear extension of $\vec\phi$ is continuous. -/
theorem continuous_phiLin {p K M' : ℕ} (G : P2Map p K M') : Continuous (phiLin G) :=
  continuous_pi fun _ => continuous_finsetSum _ fun s _ => (continuous_apply s).mul continuous_const

end UBR2

theorem perMeasure {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : PerWord G W) :
    ∃ ν, R5E.IsInvOn G ν ∧ R5E.freq ν = wfreq W := by
  obtain ⟨hW0, hS⟩ := hW
  exact ⟨UBR2.perMeas W hW0,
    ⟨UBR2.perMeas_prob W hW0, ⟨UBR2.measurable_shiftSeq, UBR2.map_perMeas W hW0⟩, UBR2.perMeas_compl G W hW0 hS⟩,
    UBR2.freq_perMeas W hW0⟩

theorem convex_freqSet {p K M' : ℕ} (G : P2Map p K M') : Convex ℝ (R5E.FreqSet G) := by
  rintro _ ⟨ν₁, h₁, rfl⟩ _ ⟨ν₂, h₂, rfl⟩ a b ha hb hab
  have := h₁.1
  have := h₂.1
  refine ⟨ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂, ⟨?_, ?_, ?_⟩, ?_⟩
  · constructor
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  · refine ⟨UBR2.measurable_shiftSeq, ?_⟩
    rw [Measure.map_add _ _ UBR2.measurable_shiftSeq, Measure.map_smul _ UBR2.measurable_shiftSeq.aemeasurable,
      Measure.map_smul _ UBR2.measurable_shiftSeq.aemeasurable, h₁.2.1.map_eq, h₂.2.1.map_eq]
  · simp only [Measure.add_apply, Measure.smul_apply, h₁.2.2, h₂.2.2, smul_eq_mul, mul_zero, add_zero]
  · funext s
    simp only [R5E.freq, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

theorem convexHull_perFreq_subset_freqSet {p K M' : ℕ} (G : P2Map p K M') :
    convexHull ℝ (PerFreq G) ⊆ R5E.FreqSet G := by
  refine convexHull_min ?_ (convex_freqSet G)
  rintro _ ⟨W, hW, rfl⟩
  exact perMeasure G W hW

/-- $\vec\phi(\texttt{FreqSetC}) \subseteq \overline{\mathcal U}$ (the combinatorial form of part 1 of `R5N.r5N_*` and continuity of $\vec\phi$).
Without Krylov–Bogolyubov, $\mathcal U = \texttt{USetC}$ follows when $\mathcal U$ is closed (the measure form of `R5N.r5Lp`). -/
theorem uSetC_subset_closure_uSet {p K M' : ℕ} (G : P2Map p K M') : USetC G ⊆ closure (R5E.USet G) := by
  rintro _ ⟨x, hx, rfl⟩
  have h1 : phiLin G x ∈ closure (phiLin G '' convexHull ℝ (PerFreq G)) :=
    image_closure_subset_closure_image (UBR2.continuous_phiLin G) ⟨x, freqSetC_subset_closure G hx, rfl⟩
  refine closure_mono ?_ h1
  rw [uSet_eq_image G]
  exact Set.image_mono (convexHull_perFreq_subset_freqSet G)

theorem uSet_eq_uSetC_of_closed {p K M' : ℕ} (G : P2Map p K M') (h : IsClosed (R5E.USet G)) :
    R5E.USet G = USetC G :=
  Set.Subset.antisymm (uSet_subset_uSetC G) fun _ hu => h.closure_subset (uSetC_subset_closure_uSet G hu)

theorem isErgMax_isMaxFreqC {p K M' : ℕ} (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M')))
    (hν : R5E.IsErgMax G ν) : IsMaxFreqC G (R5E.freq ν) := by
  refine ⟨freq_mem_freqSetC G ν hν.1, fun y hy => ?_⟩
  have hS : ∀ z ∈ PerFreq G, dotR (fvec G) z ≤ dotR (fvec G) (R5E.freq ν) := by
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨μ, hμ, hfr⟩ := perMeasure G W hW
    rw [← hfr, ← integral_fval G μ hμ, ← integral_fval G ν hν.1]
    exact hν.2.2 μ hμ
  have hT : closure (convexHull ℝ (PerFreq G)) ⊆ {z | dotR (fvec G) z ≤ dotR (fvec G) (R5E.freq ν)} :=
    closure_minimal (fun z hz => dotR_le_of_mem_convexHull _ _ _ hS z hz)
      (isClosed_le (continuous_dotR _) continuous_const)
  exact hT (freqSetC_subset_closure G hy)

end Collatz.Buchi.R3.R5N
