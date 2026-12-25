/-
The module `U_GAR` of `R3/R5E`: the maximal ergodic inequality (Garsia's proof).


Route: $S_n := \sum_{j<n}\phi\circ T^j$ ($S_0 = 0$), $F_N := \max_{0 \le n \le N}S_n \ge 0$, $A_N := \{F_N > 0\}$.
On $A_N$, $F_N \le \phi + F_N\circ T$ ($S_{m+1} = \phi + S_m\circ T$, $m \le N$), and outside $A_N$, $F_N = 0$, so
$\int_{A_N}\phi \ge \int_{A_N}F_N - \int_{A_N}F_N\circ T \ge \int F_N - \int F_N\circ T = 0$ (the last by invariance under $T$).
$A_N$ increases monotonically and its union $E$ is $\{\exists N,\ S_N > 0\}$, so $\int_E\phi \ge -C\mu(E \setminus A_N) \to 0$ (continuity of measure).
The only import is `Statements` (the lemmas of `Bochner.Set` are not used; written with `Bochner.Basic` and restricted measures).
-/
import CollatzProof.Buchi.R3.R5E.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UGAR

variable {X : Type*}

/-- The Birkhoff sum $S_n\phi(x) = \sum_{j<n}\phi(T^j x)$. -/
noncomputable def bsum (T : X → X) (φ : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  ∑ j ∈ Finset.range n, φ (T^[j] x)

/-- $F_N = \max_{0 \le n \le N} S_n\phi$ (including $S_0 = 0$). -/
noncomputable def fmax (T : X → X) (φ : X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | N + 1 => fun x => max (fmax T φ N x) (bsum T φ (N + 1) x)

lemma fmax_zero (T : X → X) (φ : X → ℝ) (x : X) : fmax T φ 0 x = 0 := rfl

lemma fmax_succ (T : X → X) (φ : X → ℝ) (N : ℕ) (x : X) :
    fmax T φ (N + 1) x = max (fmax T φ N x) (bsum T φ (N + 1) x) := rfl

lemma bsum_zero (T : X → X) (φ : X → ℝ) (x : X) : bsum T φ 0 x = 0 := by
  simp [bsum]

lemma bsum_succ (T : X → X) (φ : X → ℝ) (n : ℕ) (x : X) :
    bsum T φ (n + 1) x = φ x + bsum T φ n (T x) := by
  unfold bsum
  rw [Finset.sum_range_succ', add_comm]
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply]

lemma fmax_nonneg (T : X → X) (φ : X → ℝ) (N : ℕ) (x : X) : 0 ≤ fmax T φ N x := by
  induction N with
  | zero => rw [fmax_zero]
  | succ N ih => rw [fmax_succ]; exact le_trans ih (le_max_left _ _)

lemma le_fmax (T : X → X) (φ : X → ℝ) {n N : ℕ} (h : n ≤ N) (x : X) :
    bsum T φ n x ≤ fmax T φ N x := by
  induction N with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    rw [bsum_zero, fmax_zero]
  | succ N ih =>
    rw [fmax_succ]
    rcases Nat.lt_or_ge n (N + 1) with h' | h'
    · exact le_trans (ih (by omega)) (le_max_left _ _)
    · have hn : n = N + 1 := by omega
      subst hn
      exact le_max_right _ _

lemma fmax_mono (T : X → X) (φ : X → ℝ) {N N' : ℕ} (h : N ≤ N') (x : X) :
    fmax T φ N x ≤ fmax T φ N' x := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [fmax_succ]; exact le_trans ih (le_max_left _ _)

/-- If $F_N(x) > 0$, there is $1 \le n \le N$ with $F_N(x) = S_n\phi(x)$. -/
lemma fmax_pos_eq (T : X → X) (φ : X → ℝ) (N : ℕ) (x : X) (h : 0 < fmax T φ N x) :
    ∃ n, 1 ≤ n ∧ n ≤ N ∧ fmax T φ N x = bsum T φ n x := by
  induction N with
  | zero => rw [fmax_zero] at h; exact absurd h (lt_irrefl 0)
  | succ N ih =>
    rw [fmax_succ] at h ⊢
    rcases le_total (fmax T φ N x) (bsum T φ (N + 1) x) with h2 | h2
    · exact ⟨N + 1, by omega, le_rfl, max_eq_right h2⟩
    · rw [max_eq_left h2] at h ⊢
      obtain ⟨n, h1, h3, h4⟩ := ih h
      exact ⟨n, h1, by omega, h4⟩

/-- The key inequality: if $F_N(x) > 0$, then $F_N(x) \le \phi(x) + F_N(Tx)$. -/
lemma fmax_le_step (T : X → X) (φ : X → ℝ) (N : ℕ) (x : X) (h : 0 < fmax T φ N x) :
    fmax T φ N x ≤ φ x + fmax T φ N (T x) := by
  obtain ⟨n, h1, h2, h3⟩ := fmax_pos_eq T φ N x h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [h3, bsum_succ]
  have := le_fmax T φ (show m ≤ N by omega) (T x)
  linarith

lemma bsum_le (T : X → X) (φ : X → ℝ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) (n : ℕ) (x : X) :
    bsum T φ n x ≤ n * C := by
  induction n generalizing x with
  | zero => rw [bsum_zero]; simp
  | succ n ih =>
    rw [bsum_succ]
    have h1 := ih (T x)
    have h2 : φ x ≤ C := le_trans (le_abs_self _) (hC x)
    push_cast
    linarith

lemma fmax_le (T : X → X) (φ : X → ℝ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) (N : ℕ) (x : X) :
    fmax T φ N x ≤ N * C := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC x)
  induction N with
  | zero => rw [fmax_zero]; simp
  | succ N ih =>
    rw [fmax_succ]
    refine max_le ?_ (bsum_le T φ C hC (N + 1) x)
    push_cast
    linarith

/-- $\{\exists N,\ S_N > 0\} = \bigcup_N A_N$. -/
lemma setOf_exists_eq (T : X → X) (φ : X → ℝ) :
    {x | ∃ N, 0 < ∑ j ∈ Finset.range N, φ (T^[j] x)} = ⋃ N, {y | 0 < fmax T φ N y} := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨N, hN⟩ : ∃ N, 0 < bsum T φ N x := hx
    exact ⟨N, show 0 < fmax T φ N x from lt_of_lt_of_le hN (le_fmax T φ (le_refl N) x)⟩
  · rintro ⟨N, hN⟩
    obtain ⟨n, _, _, h⟩ := fmax_pos_eq T φ N x hN
    have hn : 0 < bsum T φ n x := by rw [← h]; exact hN
    exact ⟨n, hn⟩

variable [MeasurableSpace X]

lemma measurable_bsum {T : X → X} (hT : Measurable T) {φ : X → ℝ} (hφ : Measurable φ) (n : ℕ) :
    Measurable (bsum T φ n) := by
  unfold bsum
  exact Finset.measurable_sum _ fun j _ => hφ.comp (hT.iterate j)

lemma measurable_fmax {T : X → X} (hT : Measurable T) {φ : X → ℝ} (hφ : Measurable φ) (N : ℕ) :
    Measurable (fmax T φ N) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
    have : fmax T φ (N + 1) = fun x => max (fmax T φ N x) (bsum T φ (N + 1) x) := rfl
    rw [this]
    exact ih.max (measurable_bsum hT hφ (N + 1))

lemma measurableSet_pos {T : X → X} (hT : Measurable T) {φ : X → ℝ} (hφ : Measurable φ) (N : ℕ) :
    MeasurableSet {y | 0 < fmax T φ N y} :=
  measurableSet_lt measurable_const (measurable_fmax hT hφ N)

/-- A bounded measurable function is integrable for a finite measure (a copy of `Integrable.of_bound`, to keep the imports minimal). -/
lemma integrable_of_abs_le {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  ⟨hf.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)⟩

/-- The inequality at stage $N$: $\int_{A_N}\phi \ge 0$. -/
lemma setIntegral_pos_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (hT : MeasurePreserving T μ μ) (φ : X → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C)
    (N : ℕ) : 0 ≤ ∫ x in {y | 0 < fmax T φ N y}, φ x ∂μ := by
  have hTm : Measurable T := hT.measurable
  have hA := measurableSet_pos hTm hφ N
  have hm := measurable_fmax hTm hφ N
  have hbd : ∀ x, |fmax T φ N x| ≤ N * C := fun x => by
    rw [abs_of_nonneg (fmax_nonneg T φ N x)]
    exact fmax_le T φ C hC N x
  have hint : Integrable (fmax T φ N) μ := integrable_of_abs_le hm (N * C) hbd
  have hint2 : Integrable (fun x => fmax T φ N (T x)) μ :=
    integrable_of_abs_le (hm.comp hTm) (N * C) fun x => hbd (T x)
  have hφi : Integrable φ μ := integrable_of_abs_le hφ C hC
  -- Invariance under $T$: $\int F_N\circ T = \int F_N$
  have hcomp : ∫ x, fmax T φ N (T x) ∂μ = ∫ x, fmax T φ N x ∂μ := by
    have h := integral_map (μ := μ) hTm.aemeasurable (f := fmax T φ N) hm.aestronglyMeasurable
    rw [hT.map_eq] at h
    exact h.symm
  -- $F_N = 0$ outside $A_N$, so $\int F_N = \int_{A_N} F_N$
  have hsplit : ∫ x, fmax T φ N x ∂μ = ∫ x in {y | 0 < fmax T φ N y}, fmax T φ N x ∂μ := by
    have h0 : ∫ x in {y | 0 < fmax T φ N y}ᶜ, fmax T φ N x ∂μ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem hA.compl] with x hx
      have hx' : ¬ 0 < fmax T φ N x := hx
      exact le_antisymm (not_lt.mp hx') (fmax_nonneg T φ N x)
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) hA]
    rw [integral_add_measure hint.restrict hint.restrict, h0, add_zero]
  -- $\int_{A_N} F_N\circ T \le \int F_N\circ T$ (nonnegative)
  have hle : ∫ x in {y | 0 < fmax T φ N y}, fmax T φ N (T x) ∂μ ≤ ∫ x, fmax T φ N (T x) ∂μ :=
    integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun x => (fmax_nonneg T φ N (T x) : (0 : ℝ) ≤ _)) hint2
  -- On $A_N$, $F_N - F_N\circ T \le \phi$
  have hpt : ∫ x in {y | 0 < fmax T φ N y}, (fmax T φ N x - fmax T φ N (T x)) ∂μ ≤
      ∫ x in {y | 0 < fmax T φ N y}, φ x ∂μ := by
    refine integral_mono_ae ?_ hφi.restrict ?_
    · exact hint.restrict.sub hint2.restrict
    · filter_upwards [ae_restrict_mem hA] with x hx
      have := fmax_le_step T φ N x hx
      linarith
  have hsub : ∫ x in {y | 0 < fmax T φ N y}, (fmax T φ N x - fmax T φ N (T x)) ∂μ =
      ∫ x in {y | 0 < fmax T φ N y}, fmax T φ N x ∂μ -
        ∫ x in {y | 0 < fmax T φ N y}, fmax T φ N (T x) ∂μ :=
    integral_sub hint.restrict hint2.restrict
  linarith

/-- The limit stage: if the integrals over the monotonically increasing measurable sets $A_N$ are all nonnegative, so is the integral over their union. -/
lemma setIntegral_iUnion_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (φ : X → ℝ)
    (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) (A : ℕ → Set X)
    (hAm : ∀ N, MeasurableSet (A N)) (hmono : Monotone A)
    (hA : ∀ N, 0 ≤ ∫ x in A N, φ x ∂μ) : 0 ≤ ∫ x in ⋃ N, A N, φ x ∂μ := by
  obtain ⟨E, hE⟩ : ∃ E, E = ⋃ N, A N := ⟨_, rfl⟩
  rw [← hE]
  have hEm : MeasurableSet E := hE ▸ MeasurableSet.iUnion hAm
  have hsub : ∀ N, A N ⊆ E := fun N => hE ▸ Set.subset_iUnion A N
  have hφi : Integrable φ μ := integrable_of_abs_le hφ C hC
  have hbound : ∀ N, -(C * (μ.real E - μ.real (A N))) ≤ ∫ x in E, φ x ∂μ := by
    intro N
    have hun : A N ∪ (E \ A N) = E := by
      ext x
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact hsub N h
        · exact h
      · intro h
        by_cases h' : x ∈ A N
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩
    have hdis : Disjoint (A N) (E \ A N) := Set.disjoint_sdiff_right
    have hres : μ.restrict E = μ.restrict (A N) + μ.restrict (E \ A N) := by
      rw [← Measure.restrict_union hdis (hEm.diff (hAm N)), hun]
    rw [hres, integral_add_measure hφi.restrict hφi.restrict]
    have h1 := hA N
    have h2 : ‖∫ x in E \ A N, φ x ∂μ‖ ≤ C * (μ.restrict (E \ A N)).real Set.univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
    have h3 : (μ.restrict (E \ A N)).real Set.univ = μ.real E - μ.real (A N) := by
      rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
        measureReal_sdiff (hsub N) (hAm N)]
    rw [h3, Real.norm_eq_abs] at h2
    have h4 := neg_abs_le (∫ x in E \ A N, φ x ∂μ)
    linarith
  have hlim : Tendsto (fun N => μ.real (A N)) atTop (𝓝 (μ.real E)) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [← hE] at h1
    exact (ENNReal.tendsto_toReal (measure_ne_top μ E)).comp h1
  have hg : Tendsto (fun N => -(C * (μ.real E - μ.real (A N)))) atTop
      (𝓝 (-(C * (μ.real E - μ.real E)))) :=
    ((tendsto_const_nhds.sub hlim).const_mul C).neg
  rw [sub_self, mul_zero, neg_zero] at hg
  exact le_of_tendsto' hg hbound

end UGAR

open UGAR in
/-- The maximal ergodic inequality (Garsia's form): for a bounded measurable function $\phi$, $\int_{\{\sup_N S_N\phi > 0\}}\phi \ge 0$. -/
theorem maximal_ergodic {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (hT : MeasurePreserving T μ μ) (φ : X → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) :
    0 ≤ ∫ x in {x | ∃ N, 0 < ∑ j ∈ Finset.range N, φ (T^[j] x)}, φ x ∂μ := by
  rw [setOf_exists_eq T φ]
  exact setIntegral_iUnion_nonneg μ φ hφ C hC (fun N => {y | 0 < fmax T φ N y})
    (fun N => measurableSet_pos hT.measurable hφ N)
    (fun N N' h x hx => lt_of_lt_of_le hx (fmax_mono T φ h x))
    (fun N => setIntegral_pos_nonneg μ T hT φ hφ C hC N)

end Collatz.Buchi.R3.R5E
