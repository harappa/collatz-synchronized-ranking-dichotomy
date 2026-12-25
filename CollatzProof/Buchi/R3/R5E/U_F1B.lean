/-
The module `U_F1B` of `R3/R5E`.
Proves the two declarations listed below, without `sorry`.

* `f1_exists_ergodic`: there is an ergodic invariant probability measure on $\Sigma_g$ maximizing $f$.
  Route (using neither Krein–Milman nor ergodic decomposition):
  1. The set of maximizing measures $C := \{\mu \in \mathcal P(\Omega) \mid \mu$ is an invariant probability measure on $\Sigma_g$,
     $f\cdot\varphi(\mu) = \log\gamma\}$ ($\Omega = \mathbb N \to \mathrm{Fin}\,m$) is a closed set of the space of probability measures
     `ProbabilityMeasure Ω` (that the set of invariant measures is closed follows the route of `R5N/U_BR3.lean`; the frequency map
     is continuous since the cylinders $[s]$ are clopen), and nonempty by `f1_exists`. `ProbabilityMeasure Ω` is compact (Prokhorov).
  2. $C$ is a "face": if $\mu \in C$ is a proper convex combination $a\nu_1 + b\nu_2$ of invariant probability measures $\nu_1, \nu_2$ ($a, b > 0$, $a + b = 1$,
     coefficients in $[0, \infty]$), then the $\nu_i$ also vanish outside $\Sigma_g$, $f\cdot\varphi$ is preserved by
     convex combinations, and the value of each $\nu_i$ is at most $\log\gamma$ by `f1_upper`, so both equal $\log\gamma$.
  3. List all cylinders $[v]$ (the first $N$ letters are $v$) as $e_0, e_1, \ldots$; let $D_0 := C$ and $D_{k+1} :=$ the set of points of $D_k$ maximizing
     $\mu[e_k]$. Each $D_k$ is a nonempty closed set (the maximum of a continuous function on a compact set), and there is a point $\mu$ in the intersection.
     If $\mu = a\nu_1 + b\nu_2$, then by induction $\nu_1, \nu_2 \in D_k$ (if a convex combination of maximal values is maximal, both are maximal), hence
     $\nu_1[e_k] = \mu[e_k]$ for every $k$, and the cylinder values determine a finite measure (the π-system
     of sets determined by the image of the first $N$ letters and `ext_of_generate_finite`), so $\nu_1 = \mu$.
  4. Ergodicity from the property in 3 (not a proper convex combination of invariant probability measures): if an invariant set $s$ has $0 < \mu(s) < 1$, then
     $\mu = \mu(s)\,\mu[\cdot \mid s] + \mu(s^c)\,\mu[\cdot \mid s^c]$, and $\mu[\cdot \mid s] = \mu$ contradicts $\mu(s^c) = 0$.
     (The same argument as Mathlib's `Ergodic.of_mem_extremePoints`; `Mathlib.Dynamics.Ergodic.Extreme` is not in the range of the imports,
     so it is written directly here.)
  Maximality: by `f1_upper`, every invariant $\nu'$ has $\int f\,d\nu' \le \log\gamma = \int f\,d\mu$ (`integral_fval`).
* `r5F_1_thm`: the first item is `f1_upper`, the second is the above, the third is the second item of `r5F1M` of `R5N`.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_F1A

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UF1B

open scoped ENNReal NNReal

/-! ### Basics of the sequence space (copied from the lemmas of the namespace `UBR3` of `R5N/U_BR3.lean`) -/

lemma continuous_shift {m : ℕ} : Continuous (shiftSeq : (ℕ → Fin m) → ℕ → Fin m) :=
  continuous_pi fun n => continuous_apply (n + 1)

lemma measurable_shift {m : ℕ} : Measurable (shiftSeq : (ℕ → Fin m) → ℕ → Fin m) :=
  continuous_shift.measurable

/-- The measure of a clopen set is continuous in the weak topology on probability measures (the boundary is empty). -/
lemma continuous_apply_clopen {m : ℕ} {E : Set (ℕ → Fin m)} (hE : IsClopen E) :
    Continuous (fun μ : ProbabilityMeasure (ℕ → Fin m) => μ E) := by
  rw [continuous_iff_continuousAt]
  intro μ
  have hfr : μ (frontier E) = 0 := by
    rw [isClopen_iff_frontier_eq_empty.mp hE]
    simp
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto tendsto_id hfr

/-- The set $C_n$ of sequences whose head of length $n$ is the head of the path of some positive integer ($\Sigma_g = \bigcap_nC_n$). -/
def headSet {p K M' : ℕ} (G : P2Map p K M') (n : ℕ) : Set (ℕ → Fin (p ^ K * M')) :=
  {ω | ∃ x, 1 ≤ x ∧ ∀ l < n, orb G x l = ω l}

lemma sigmaSet_eq_iInter {p K M' : ℕ} (G : P2Map p K M') :
    SigmaSet G = ⋂ n, headSet G n := by
  ext ω
  simp only [SigmaSet, InSigma, headSet, Set.mem_ofPred_eq, Set.mem_iInter]

lemma continuous_restrict {m : ℕ} (n : ℕ) :
    Continuous (fun ω : ℕ → Fin m => fun l : Fin n => ω l) :=
  continuous_pi fun l => continuous_apply (l : ℕ)

lemma isClopen_headSet {p K M' : ℕ} (G : P2Map p K M') (n : ℕ) : IsClopen (headSet G n) := by
  have h : headSet G n = (fun ω : ℕ → Fin (p ^ K * M') => fun l : Fin n => ω l) ⁻¹'
      {v | ∃ x, 1 ≤ x ∧ ∀ l : Fin n, orb G x l = v l} := by
    ext ω
    simp only [headSet, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, fun l => h l l.2⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, fun l hl => h ⟨l, hl⟩⟩
  rw [h]
  exact (isClopen_discrete _).preimage (continuous_restrict n)

lemma isClopen_cyl0 {m : ℕ} (s : Fin m) : IsClopen {ω : ℕ → Fin m | ω 0 = s} :=
  (isClopen_discrete ({s} : Set (Fin m))).preimage (continuous_apply 0)

/-- The set of `IsInvOn` written with probability measures. -/
def invSet {p K M' : ℕ} (G : P2Map p K M') : Set (ProbabilityMeasure (ℕ → Fin (p ^ K * M'))) :=
  {μ | IsInvOn G (μ : Measure (ℕ → Fin (p ^ K * M')))}

lemma apply_eq_one_iff {m : ℕ} (μ : ProbabilityMeasure (ℕ → Fin m)) (E : Set (ℕ → Fin m)) :
    μ E = 1 ↔ (μ : Measure (ℕ → Fin m)) E = 1 := by
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact ENNReal.coe_eq_one.symm

lemma invSet_eq {p K M' : ℕ} (G : P2Map p K M') :
    invSet G = {μ | μ.map shiftSeq = μ} ∩ ⋂ n, {μ | μ (headSet G n) = 1} := by
  ext μ
  simp only [invSet, IsInvOn, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  have hprob : IsProbabilityMeasure (μ : Measure (ℕ → Fin (p ^ K * M'))) := inferInstance
  have hmap : μ.map shiftSeq = μ ↔
      MeasurePreserving shiftSeq (μ : Measure (ℕ → Fin (p ^ K * M')))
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
  have hsig : (μ : Measure (ℕ → Fin (p ^ K * M'))) (SigmaSet G)ᶜ = 0 ↔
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
    Continuous (fun μ : ProbabilityMeasure (ℕ → Fin m) => freq (μ : Measure (ℕ → Fin m))) := by
  refine continuous_pi fun s => ?_
  have h : (fun μ : ProbabilityMeasure (ℕ → Fin m) => freq (μ : Measure (ℕ → Fin m)) s) =
      fun μ => ((μ {ω : ℕ → Fin m | ω 0 = s} : NNReal) : ℝ) := rfl
  rw [h]
  exact NNReal.continuous_coe.comp (continuous_apply_clopen (isClopen_cyl0 s))

/-! ### Cylinders, and uniqueness of finite measures by their cylinder values -/

/-- The first $N$ letters. -/
def pre {m : ℕ} (N : ℕ) (ω : ℕ → Fin m) : Fin N → Fin m := fun i => ω i

lemma continuous_pre {m : ℕ} (N : ℕ) : Continuous (pre (m := m) N) :=
  continuous_pi fun i => continuous_apply (i : ℕ)

lemma measurable_pre {m : ℕ} (N : ℕ) : Measurable (pre (m := m) N) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)

/-- The cylinder index $(N, v)$ ($v$ a word of length $N$). Countable. -/
abbrev CylIdx (m : ℕ) := Σ N : ℕ, (Fin N → Fin m)

/-- The cylinder $[v] = \{\omega \mid \omega_0 \ldots \omega_{N-1} = v\}$. -/
def cyl {m : ℕ} (j : CylIdx m) : Set (ℕ → Fin m) := pre j.1 ⁻¹' {j.2}

lemma isClopen_cyl {m : ℕ} (j : CylIdx m) : IsClopen (cyl j) :=
  (isClopen_discrete _).preimage (continuous_pre j.1)

/-- The family of sets determined by the image of the first $N$ letters (a π-system). -/
def preSets (m : ℕ) : Set (Set (ℕ → Fin m)) :=
  {S | ∃ (N : ℕ) (T : Set (Fin N → Fin m)), S = pre N ⁻¹' T}

lemma isPiSystem_preSets (m : ℕ) : IsPiSystem (preSets m) := by
  rintro _ ⟨N, T, rfl⟩ _ ⟨N', T', rfl⟩ _
  refine ⟨max N N', {v | (fun i : Fin N => v (Fin.castLE (le_max_left N N') i)) ∈ T ∧
    (fun i : Fin N' => v (Fin.castLE (le_max_right N N') i)) ∈ T'}, ?_⟩
  ext ω
  exact Iff.rfl

lemma pi_eq_generateFrom_preSets (m : ℕ) :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin m)) = MeasurableSpace.generateFrom (preSets m) := by
  apply le_antisymm
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨i, A, -, rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨i + 1, {v | v (Fin.last i) ∈ A}, ?_⟩
    ext ω
    exact Iff.rfl
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨N, T, rfl⟩
    exact measurable_pre N T.to_countable.measurableSet

/-- Finite measures with equal cylinder values are equal. -/
lemma measure_ext_cyl {m : ℕ} {μ ν : Measure (ℕ → Fin m)} [IsFiniteMeasure μ]
    (h : ∀ j : CylIdx m, μ (cyl j) = ν (cyl j)) : μ = ν := by
  have hmap : ∀ N, μ.map (pre N) = ν.map (pre N) := by
    intro N
    rw [Measure.ext_iff_singleton]
    intro v
    rw [Measure.map_apply (measurable_pre N) (measurableSet_singleton v),
      Measure.map_apply (measurable_pre N) (measurableSet_singleton v)]
    exact h ⟨N, v⟩
  have hP : ∀ s ∈ preSets m, μ s = ν s := by
    rintro _ ⟨N, T, rfl⟩
    have hT : MeasurableSet T := T.to_countable.measurableSet
    rw [← Measure.map_apply (measurable_pre N) hT, ← Measure.map_apply (measurable_pre N) hT, hmap N]
  refine ext_of_generate_finite (preSets m) (pi_eq_generateFrom_preSets m) (isPiSystem_preSets m) hP ?_
  exact hP _ ⟨0, Set.univ, rfl⟩

/-! ### Arithmetic of convex combinations -/

lemma real_mix_eq {a b x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hz : z = a * x + b * y) (hx : x ≤ z) (hy : y ≤ z) : x = z ∧ y = z := by
  have key : a * (z - x) + b * (z - y) = 0 := by
    have hz' : z = (a + b) * z := by rw [hab, one_mul]
    linarith
  have h1 : 0 ≤ a * (z - x) := mul_nonneg ha.le (sub_nonneg.2 hx)
  have h2 : 0 ≤ b * (z - y) := mul_nonneg hb.le (sub_nonneg.2 hy)
  have e1 : a * (z - x) = 0 := by linarith
  have e2 : b * (z - y) = 0 := by linarith
  rcases mul_eq_zero.mp e1 with h | h
  · exact absurd h ha.ne'
  rcases mul_eq_zero.mp e2 with h' | h'
  · exact absurd h' hb.ne'
  exact ⟨by linarith, by linarith⟩

lemma ne_top_of_mix_left {a b : ℝ≥0∞} (hab : a + b = 1) : a ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq hab)

lemma ne_top_of_mix_right {a b : ℝ≥0∞} (hab : a + b = 1) : b ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hab)

lemma toReal_mix {a b x y : ℝ≥0∞} (hab : a + b = 1) (hx : x ≠ ∞) (hy : y ≠ ∞) :
    (a * x + b * y).toReal = a.toReal * x.toReal + b.toReal * y.toReal := by
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ne_top_of_mix_left hab) hx)
      (ENNReal.mul_ne_top (ne_top_of_mix_right hab) hy), ENNReal.toReal_mul, ENNReal.toReal_mul]

lemma toReal_mix_coef {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    0 < a.toReal ∧ 0 < b.toReal ∧ a.toReal + b.toReal = 1 := by
  refine ⟨ENNReal.toReal_pos ha.ne' (ne_top_of_mix_left hab),
    ENNReal.toReal_pos hb.ne' (ne_top_of_mix_right hab), ?_⟩
  rw [← ENNReal.toReal_add (ne_top_of_mix_left hab) (ne_top_of_mix_right hab), hab, ENNReal.toReal_one]

lemma ennreal_mix_eq {a b x y z : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hz : z = a * x + b * y) (hx : x ≤ z) (hy : y ≤ z) (hzt : z ≠ ∞) : x = z ∧ y = z := by
  have hxt : x ≠ ∞ := ne_top_of_le_ne_top hzt hx
  have hyt : y ≠ ∞ := ne_top_of_le_ne_top hzt hy
  obtain ⟨ha', hb', hab'⟩ := toReal_mix_coef ha hb hab
  have hr : z.toReal = a.toReal * x.toReal + b.toReal * y.toReal := by
    rw [hz, toReal_mix hab hxt hyt]
  obtain ⟨e1, e2⟩ := real_mix_eq ha' hb' hab' hr (ENNReal.toReal_mono hzt hx) (ENNReal.toReal_mono hzt hy)
  exact ⟨(ENNReal.toReal_eq_toReal_iff' hxt hzt).mp e1, (ENNReal.toReal_eq_toReal_iff' hyt hzt).mp e2⟩

lemma pm_le_iff {m : ℕ} (μ ν : ProbabilityMeasure (ℕ → Fin m)) (E : Set (ℕ → Fin m)) :
    μ E ≤ ν E ↔ (μ : Measure (ℕ → Fin m)) E ≤ (ν : Measure (ℕ → Fin m)) E := by
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact ENNReal.coe_le_coe.symm

/-! ### The sequence maximizing the cylinder values in turn -/

section Extreme

variable {m : ℕ}

/-- $D_0 = C$, $D_{k+1} =$ the set of points of $D_k$ maximizing $\mu[e_k]$. -/
def D (C : Set (ProbabilityMeasure (ℕ → Fin m))) (e : ℕ → CylIdx m) :
    ℕ → Set (ProbabilityMeasure (ℕ → Fin m))
  | 0 => C
  | k + 1 => {μ | μ ∈ D C e k ∧ ∀ μ' ∈ D C e k, μ' (cyl (e k)) ≤ μ (cyl (e k))}

lemma D_succ_subset (C : Set (ProbabilityMeasure (ℕ → Fin m))) (e : ℕ → CylIdx m) (k : ℕ) :
    D C e (k + 1) ⊆ D C e k := fun _ h => h.1

lemma D_closed {C : Set (ProbabilityMeasure (ℕ → Fin m))} (hC : IsClosed C) (e : ℕ → CylIdx m) (k : ℕ) :
    IsClosed (D C e k) := by
  induction k with
  | zero => exact hC
  | succ k ih =>
    have hEq : D C e (k + 1) =
        D C e k ∩ ⋂ μ' ∈ D C e k, {μ | μ' (cyl (e k)) ≤ μ (cyl (e k))} := by
      ext μ
      simp only [D, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hEq]
    exact ih.inter (isClosed_biInter fun μ' _ =>
      isClosed_le continuous_const (continuous_apply_clopen (isClopen_cyl (e k))))

lemma D_nonempty {C : Set (ProbabilityMeasure (ℕ → Fin m))} (hC : IsClosed C) (hne : C.Nonempty)
    (e : ℕ → CylIdx m) (k : ℕ) : (D C e k).Nonempty := by
  induction k with
  | zero => exact hne
  | succ k ih =>
    obtain ⟨μ, hμ, hmax⟩ := (D_closed hC e k).isCompact.exists_isMaxOn ih
      (continuous_apply_clopen (isClopen_cyl (e k))).continuousOn
    exact ⟨μ, hμ, fun μ' h => hmax h⟩

/-- A closed nonempty "face" $C$ has a point that is not a proper convex combination of invariant probability measures (in place of Krein–Milman). -/
theorem exists_extreme (C : Set (ProbabilityMeasure (ℕ → Fin m))) (hC : IsClosed C) (hne : C.Nonempty)
    (P : ProbabilityMeasure (ℕ → Fin m) → ProbabilityMeasure (ℕ → Fin m) → Prop)
    (hface : ∀ μ ∈ C, ∀ ν₁ ν₂ : ProbabilityMeasure (ℕ → Fin m), ∀ a b : ℝ≥0∞, 0 < a → 0 < b → a + b = 1 →
      (μ : Measure (ℕ → Fin m)) = a • (ν₁ : Measure (ℕ → Fin m)) + b • (ν₂ : Measure (ℕ → Fin m)) →
      P ν₁ ν₂ → ν₁ ∈ C ∧ ν₂ ∈ C) :
    ∃ μ ∈ C, ∀ ν₁ ν₂ : ProbabilityMeasure (ℕ → Fin m), ∀ a b : ℝ≥0∞, 0 < a → 0 < b → a + b = 1 →
      (μ : Measure (ℕ → Fin m)) = a • (ν₁ : Measure (ℕ → Fin m)) + b • (ν₂ : Measure (ℕ → Fin m)) →
      P ν₁ ν₂ → ν₁ = μ := by
  have : Nonempty (CylIdx m) := ⟨⟨0, fun i => i.elim0⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (CylIdx m)
  obtain ⟨μ, hμ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (D C e)
    (D_succ_subset C e) (D_nonempty hC hne e) (D_closed hC e 0).isCompact (D_closed hC e)
  rw [Set.mem_iInter] at hμ
  refine ⟨μ, hμ 0, ?_⟩
  intro ν₁ ν₂ a b ha hb hab hmix hP
  have hval : ∀ c : Set (ℕ → Fin m), (μ : Measure (ℕ → Fin m)) c =
      a * (ν₁ : Measure (ℕ → Fin m)) c + b * (ν₂ : Measure (ℕ → Fin m)) c := by
    intro c
    rw [hmix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  have hmem : ∀ k, ν₁ ∈ D C e k ∧ ν₂ ∈ D C e k := by
    intro k
    induction k with
    | zero => exact hface μ (hμ 0) ν₁ ν₂ a b ha hb hab hmix hP
    | succ k ih =>
      have hμk := (hμ (k + 1)).2
      have h1 := (pm_le_iff _ _ _).mp (hμk ν₁ ih.1)
      have h2 := (pm_le_iff _ _ _).mp (hμk ν₂ ih.2)
      obtain ⟨e1, e2⟩ := ennreal_mix_eq ha hb hab (hval _) h1 h2 (measure_ne_top _ _)
      refine ⟨⟨ih.1, fun μ' h => (hμk μ' h).trans ((pm_le_iff _ _ _).mpr e1.ge)⟩,
        ⟨ih.2, fun μ' h => (hμk μ' h).trans ((pm_le_iff _ _ _).mpr e2.ge)⟩⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_ext_cyl
  intro j
  obtain ⟨k, rfl⟩ := he j
  have a1 := (pm_le_iff _ _ _).mp ((hμ (k + 1)).2 ν₁ (hmem k).1)
  have a2 := (pm_le_iff _ _ _).mp ((hmem (k + 1)).1.2 μ (hμ k))
  exact le_antisymm a1 a2

/-- An invariant probability measure that is not a proper convex combination of invariant ones is ergodic (the argument of `Ergodic.of_mem_extremePoints`). -/
theorem ergodic_of_extreme (μ : ProbabilityMeasure (ℕ → Fin m))
    (hμ : MeasurePreserving shiftSeq (μ : Measure (ℕ → Fin m)) (μ : Measure (ℕ → Fin m)))
    (hext : ∀ ν₁ ν₂ : ProbabilityMeasure (ℕ → Fin m), ∀ a b : ℝ≥0∞, 0 < a → 0 < b → a + b = 1 →
      (μ : Measure (ℕ → Fin m)) = a • (ν₁ : Measure (ℕ → Fin m)) + b • (ν₂ : Measure (ℕ → Fin m)) →
      (MeasurePreserving shiftSeq (ν₁ : Measure (ℕ → Fin m)) (ν₁ : Measure (ℕ → Fin m)) ∧
        MeasurePreserving shiftSeq (ν₂ : Measure (ℕ → Fin m)) (ν₂ : Measure (ℕ → Fin m))) → ν₁ = μ) :
    Ergodic shiftSeq (μ : Measure (ℕ → Fin m)) := by
  refine ⟨hμ, ⟨fun s hs hinv => ?_⟩⟩
  rw [Filter.eventuallyEmptyOrUniv_iff]
  by_cases h0 : (μ : Measure (ℕ → Fin m)) s = 0
  · right
    rw [ae_iff]
    simpa using h0
  by_cases h1 : (μ : Measure (ℕ → Fin m)) sᶜ = 0
  · left
    rw [ae_iff]
    exact h1
  exfalso
  have hst : (μ : Measure (ℕ → Fin m)) s ≠ ∞ := measure_ne_top _ _
  have hct : (μ : Measure (ℕ → Fin m)) sᶜ ≠ ∞ := measure_ne_top _ _
  have hp1 : IsProbabilityMeasure (((μ : Measure (ℕ → Fin m)) s)⁻¹ • (μ : Measure (ℕ → Fin m)).restrict s) :=
    ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 hst]⟩
  have hp2 : IsProbabilityMeasure
      (((μ : Measure (ℕ → Fin m)) sᶜ)⁻¹ • (μ : Measure (ℕ → Fin m)).restrict sᶜ) :=
    ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h1 hct]⟩
  let ν₁ : ProbabilityMeasure (ℕ → Fin m) := ⟨_, hp1⟩
  let ν₂ : ProbabilityMeasure (ℕ → Fin m) := ⟨_, hp2⟩
  have hmp1 : MeasurePreserving shiftSeq (ν₁ : Measure (ℕ → Fin m)) (ν₁ : Measure (ℕ → Fin m)) := by
    have h := hμ.restrict_preimage hs
    rw [hinv] at h
    exact h.smul_measure _
  have hmp2 : MeasurePreserving shiftSeq (ν₂ : Measure (ℕ → Fin m)) (ν₂ : Measure (ℕ → Fin m)) := by
    have h := hμ.restrict_preimage hs.compl
    rw [Set.preimage_compl, hinv] at h
    exact h.smul_measure _
  have hsum : (μ : Measure (ℕ → Fin m)) s + (μ : Measure (ℕ → Fin m)) sᶜ = 1 := by
    rw [measure_add_measure_compl hs, measure_univ]
  have hmix : (μ : Measure (ℕ → Fin m)) =
      (μ : Measure (ℕ → Fin m)) s • (ν₁ : Measure (ℕ → Fin m)) +
        (μ : Measure (ℕ → Fin m)) sᶜ • (ν₂ : Measure (ℕ → Fin m)) := by
    change (μ : Measure (ℕ → Fin m)) =
      (μ : Measure (ℕ → Fin m)) s • (((μ : Measure (ℕ → Fin m)) s)⁻¹ • (μ : Measure (ℕ → Fin m)).restrict s) +
        (μ : Measure (ℕ → Fin m)) sᶜ •
          (((μ : Measure (ℕ → Fin m)) sᶜ)⁻¹ • (μ : Measure (ℕ → Fin m)).restrict sᶜ)
    rw [smul_smul, smul_smul, ENNReal.mul_inv_cancel h0 hst, ENNReal.mul_inv_cancel h1 hct, one_smul,
      one_smul, Measure.restrict_add_restrict_compl hs]
  have heq := hext ν₁ ν₂ _ _ (pos_iff_ne_zero.2 h0) (pos_iff_ne_zero.2 h1) hsum hmix ⟨hmp1, hmp2⟩
  have hc : (ν₁ : Measure (ℕ → Fin m)) sᶜ = (μ : Measure (ℕ → Fin m)) sᶜ := by rw [heq]
  apply h1
  rw [← hc]
  change (((μ : Measure (ℕ → Fin m)) s)⁻¹ • (μ : Measure (ℕ → Fin m)).restrict s) sᶜ = 0
  rw [Measure.smul_apply, Measure.restrict_apply hs.compl, Set.compl_inter_self, measure_empty, smul_eq_mul,
    mul_zero]

end Extreme

/-! ### The set of maximizing measures -/

/-- The set $C$ of maximizing measures (written with probability measures). -/
def maxSet {p K M' : ℕ} (G : P2Map p K M') : Set (ProbabilityMeasure (ℕ → Fin (p ^ K * M'))) :=
  {μ | μ ∈ invSet G ∧ R5N.dotR (R5N.fvec G) (freq (μ : Measure (ℕ → Fin (p ^ K * M')))) = Real.log G.gam}

lemma isClosed_maxSet {p K M' : ℕ} (G : P2Map p K M') : IsClosed (maxSet G) :=
  (isClosed_invSet G).inter
    (isClosed_eq ((R5N.continuous_dotR _).comp continuous_freq) continuous_const)

lemma maxSet_nonempty {p K M' : ℕ} (G : P2Map p K M') : (maxSet G).Nonempty := by
  obtain ⟨ν, hν, hint⟩ := f1_exists G
  refine ⟨⟨ν, hν.1⟩, hν, ?_⟩
  change R5N.dotR (R5N.fvec G) (freq ν) = Real.log G.gam
  rw [← R5N.integral_fval G ν hν]
  exact hint

/-- $C$ is a face: if a point of $C$ is a proper convex combination of invariant probability measures, both are in $C$. -/
lemma maxSet_face {p K M' : ℕ} (G : P2Map p K M') :
    ∀ μ ∈ maxSet G, ∀ ν₁ ν₂ : ProbabilityMeasure (ℕ → Fin (p ^ K * M')), ∀ a b : ℝ≥0∞,
      0 < a → 0 < b → a + b = 1 →
      (μ : Measure (ℕ → Fin (p ^ K * M'))) =
        a • (ν₁ : Measure (ℕ → Fin (p ^ K * M'))) + b • (ν₂ : Measure (ℕ → Fin (p ^ K * M'))) →
      (MeasurePreserving shiftSeq (ν₁ : Measure (ℕ → Fin (p ^ K * M'))) (ν₁ : Measure (ℕ → Fin (p ^ K * M'))) ∧
        MeasurePreserving shiftSeq (ν₂ : Measure (ℕ → Fin (p ^ K * M')))
          (ν₂ : Measure (ℕ → Fin (p ^ K * M')))) →
      ν₁ ∈ maxSet G ∧ ν₂ ∈ maxSet G := by
  intro μ hμ ν₁ ν₂ a b ha hb hab hmix hmp
  have hSig : (μ : Measure (ℕ → Fin (p ^ K * M'))) (SigmaSet G)ᶜ = 0 := hμ.1.2.2
  rw [hmix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    add_eq_zero] at hSig
  have h1Sig : (ν₁ : Measure (ℕ → Fin (p ^ K * M'))) (SigmaSet G)ᶜ = 0 :=
    (mul_eq_zero.mp hSig.1).resolve_left ha.ne'
  have h2Sig : (ν₂ : Measure (ℕ → Fin (p ^ K * M'))) (SigmaSet G)ᶜ = 0 :=
    (mul_eq_zero.mp hSig.2).resolve_left hb.ne'
  have hinv1 : IsInvOn G (ν₁ : Measure (ℕ → Fin (p ^ K * M'))) := ⟨inferInstance, hmp.1, h1Sig⟩
  have hinv2 : IsInvOn G (ν₂ : Measure (ℕ → Fin (p ^ K * M'))) := ⟨inferInstance, hmp.2, h2Sig⟩
  have hfreq : ∀ s, freq (μ : Measure (ℕ → Fin (p ^ K * M'))) s =
      a.toReal * freq (ν₁ : Measure (ℕ → Fin (p ^ K * M'))) s +
        b.toReal * freq (ν₂ : Measure (ℕ → Fin (p ^ K * M'))) s := by
    intro s
    simp only [freq]
    rw [hmix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      toReal_mix hab (measure_ne_top _ _) (measure_ne_top _ _)]
  have hdot : R5N.dotR (R5N.fvec G) (freq (μ : Measure (ℕ → Fin (p ^ K * M')))) =
      a.toReal * R5N.dotR (R5N.fvec G) (freq (ν₁ : Measure (ℕ → Fin (p ^ K * M')))) +
        b.toReal * R5N.dotR (R5N.fvec G) (freq (ν₂ : Measure (ℕ → Fin (p ^ K * M')))) := by
    simp only [R5N.dotR, hfreq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hle1 : R5N.dotR (R5N.fvec G) (freq (ν₁ : Measure (ℕ → Fin (p ^ K * M')))) ≤ Real.log G.gam := by
    rw [← R5N.integral_fval G _ hinv1]
    exact f1_upper G _ hinv1
  have hle2 : R5N.dotR (R5N.fvec G) (freq (ν₂ : Measure (ℕ → Fin (p ^ K * M')))) ≤ Real.log G.gam := by
    rw [← R5N.integral_fval G _ hinv2]
    exact f1_upper G _ hinv2
  obtain ⟨ha', hb', hab'⟩ := toReal_mix_coef ha hb hab
  have hL : Real.log G.gam =
      a.toReal * R5N.dotR (R5N.fvec G) (freq (ν₁ : Measure (ℕ → Fin (p ^ K * M')))) +
        b.toReal * R5N.dotR (R5N.fvec G) (freq (ν₂ : Measure (ℕ → Fin (p ^ K * M')))) := by
    rw [← hdot]
    exact hμ.2.symm
  obtain ⟨e1, e2⟩ := real_mix_eq ha' hb' hab' hL hle1 hle2
  exact ⟨⟨hinv1, e1⟩, ⟨hinv2, e2⟩⟩

end UF1B

/-- The opening of the upstream result containing `r5H_1_stmt`: an ergodic maximizing measure exists (the set of maximizing measures is a
face of a weak-* compact convex set, by Krein–Milman it has extreme points, and extreme points are ergodic: `Ergodic.of_mem_extremePoints`). The proof here,
in place of Krein–Milman, takes a point of the intersection of the sequence of closed sets maximizing the cylinder values in turn (`UF1B.exists_extreme`),
and shows ergodicity directly from that point not being a proper convex combination (`UF1B.ergodic_of_extreme`; see the head of the file). -/
theorem f1_exists_ergodic {p K M' : ℕ} (G : P2Map p K M') : ∃ ν, IsErgMax G ν := by
  obtain ⟨μ, hμC, hext⟩ := UF1B.exists_extreme (UF1B.maxSet G) (UF1B.isClosed_maxSet G)
    (UF1B.maxSet_nonempty G) _ (UF1B.maxSet_face G)
  have hinv : IsInvOn G (μ : Measure (ℕ → Fin (p ^ K * M'))) := hμC.1
  refine ⟨μ, hinv, UF1B.ergodic_of_extreme μ hinv.2.1 hext, ?_⟩
  intro ν' hν'
  rw [R5N.integral_fval G _ hinv, hμC.2]
  exact f1_upper G ν' hν'

theorem r5F_1_thm : r5F_1_stmt := by
  intro p K M' G
  exact ⟨fun ν hν => f1_upper G ν hν, f1_exists_ergodic G, (R5N.r5F1M p K M' G).2⟩

end Collatz.Buchi.R3.R5E
