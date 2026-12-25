/-
The module `U_KAC` of `R3/R5E`.

Kac's lemma (ergodic, the form not assuming invertibility, bounded integrand). Route of the proof:
$Q_j := \{x \mid T^{k+1}x \notin A\ (k < j)\}$, $C_j := A \cap Q_j$ (points of $A$ that do not return to $A$ at times $1, \ldots, j$),
$P_j := A^c \cap Q_j$ (points not in $A$ at times $0, \ldots, j$); then $Q_j = C_j \sqcup P_j$, $T^{-1}P_j = Q_{j+1}$, and $Q_0$ is everything.
Hence for $b_j := \int_{P_j} F\circ T^j$, $\int_{C_{j+1}} F\circ T^{j+1} = b_j - b_{j+1}$ and $\int_{C_0} F = \int F - b_0$, so
$\sum_{j \le n}\int_{C_j}F\circ T^j = \int F - b_n$. $Z := \{x \mid T^kx \notin A\ (k \ge 0)\}$ satisfies $Z \subseteq T^{-1}Z$, so
by ergodicity it has measure 0 or 1; it is disjoint from $A$ and $\mu(A) > 0$, so 0. A point outside $Z$ is eventually outside $P_n$, so dominated
convergence with the constant bound $C$ gives $b_n \to 0$. Almost every point of $A$ returns (the set of non-returning points is $T^{-1}Z$, of measure 0), and
at a returning point $x$, $x \in C_j \iff j < r_A(x)$. $\int_A r_A \le \sum_j\mu(C_j) \le 1$ ($\sum_{j<n}\mu(C_j) + \mu(Q_n) = 1$), and dominated convergence
with the bound $C r_A$ exchanges the limits. Mathlib's dominated convergence theorem and the lemmas on integrals over sets are outside the import closure, so
dominated convergence is built in 2 lines from `tendsto_setToFun_of_dominated_convergence`, which `Bochner/Basic` brings in (`tendsto_integral_dct`),
and $\int_A = \int$ is obtained from `Measure.restrict_add_restrict_compl`.
-/
import CollatzProof.Buchi.R3.R5E.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UKAC

variable {X : Type*} (T : X → X) (A : Set X)

/-- Points not in $A$ at times $1, \ldots, j$. -/
def Qs (j : ℕ) : Set X := {x | ∀ k < j, T^[k + 1] x ∉ A}

/-- Points of $A$ that do not return to $A$ at times $1, \ldots, j$. -/
def Cs (j : ℕ) : Set X := A ∩ Qs T A j

/-- Points not in $A$ at times $0, \ldots, j$. -/
def Ps (j : ℕ) : Set X := Aᶜ ∩ Qs T A j

/-- Points never in $A$. -/
def Zs : Set X := {x | ∀ k, T^[k] x ∉ A}

theorem Qs_zero : Qs T A 0 = Set.univ := by
  ext x; simp [Qs]

theorem Cs_zero : Cs T A 0 = A := by
  simp [Cs, Qs_zero]

theorem Ps_zero : Ps T A 0 = Aᶜ := by
  simp [Ps, Qs_zero]

theorem preimage_Ps (j : ℕ) : T ⁻¹' Ps T A j = Qs T A (j + 1) := by
  ext x
  simp only [Ps, Qs, Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k =>
      rw [show T^[k + 1 + 1] x = T^[k + 1] (T x) from Function.iterate_succ_apply T (k + 1) x]
      exact h k (by omega)
  · intro h
    refine ⟨by simpa using h 0 (by omega), fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rwa [show T^[k + 1 + 1] x = T^[k + 1] (T x) from Function.iterate_succ_apply T (k + 1) x] at this

theorem Cs_union_Ps (j : ℕ) : Cs T A j ∪ Ps T A j = Qs T A j := by
  ext x; by_cases hx : x ∈ A <;> simp [Cs, Ps, hx]

theorem disjoint_Cs_Ps (j : ℕ) : Disjoint (Cs T A j) (Ps T A j) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact hx'.1 hx.1

theorem preimage_Zs : T ⁻¹' Zs T A = {x | ∀ k, T^[k + 1] x ∉ A} := by
  ext x
  simp only [Zs, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro h k
    rw [show T^[k + 1] x = T^[k] (T x) from Function.iterate_succ_apply T k x]
    exact h k
  · intro h k
    rw [← show T^[k + 1] x = T^[k] (T x) from Function.iterate_succ_apply T k x]
    exact h k

theorem Zs_subset_preimage : Zs T A ⊆ T ⁻¹' Zs T A := by
  intro x hx
  rw [preimage_Zs]
  intro k
  exact hx (k + 1)

/-! ### Measurability -/

variable {T A}

theorem measurableSet_Qs [MeasurableSpace X] (hTm : Measurable T) (hA : MeasurableSet A) (j : ℕ) :
    MeasurableSet (Qs T A j) := by
  have : Qs T A j = ⋂ k ∈ Finset.range j, (T^[k + 1]) ⁻¹' Aᶜ := by
    ext x; simp [Qs]
  rw [this]
  exact Finset.measurableSet_biInter _ fun k _ => (hTm.iterate (k + 1)) hA.compl

theorem measurableSet_Cs [MeasurableSpace X] (hTm : Measurable T) (hA : MeasurableSet A) (j : ℕ) :
    MeasurableSet (Cs T A j) :=
  hA.inter (measurableSet_Qs hTm hA j)

theorem measurableSet_Ps [MeasurableSpace X] (hTm : Measurable T) (hA : MeasurableSet A) (j : ℕ) :
    MeasurableSet (Ps T A j) :=
  hA.compl.inter (measurableSet_Qs hTm hA j)

theorem measurableSet_Zs [MeasurableSpace X] (hTm : Measurable T) (hA : MeasurableSet A) :
    MeasurableSet (Zs T A) := by
  have : Zs T A = ⋂ k, (T^[k]) ⁻¹' Aᶜ := by
    ext x; simp [Zs]
  rw [this]
  exact MeasurableSet.iInter fun k => (hTm.iterate k) hA.compl

/-! ### Return times -/

variable (T A)

theorem retTime_eq_zero_iff (x : X) : retTime T A x = 0 ↔ ∀ k, T^[k + 1] x ∉ A := by
  classical
  unfold retTime
  split_ifs with h
  · constructor
    · intro h0
      exact absurd h0 (by have := (Nat.find_spec h).1; omega)
    · intro hk
      obtain ⟨r, hr1, hrA⟩ := h
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      exact absurd hrA (hk k)
  · simp only [true_iff]
    intro k hk
    exact h ⟨k + 1, by omega, hk⟩

theorem retTime_eq_succ_iff (x : X) (n : ℕ) :
    retTime T A x = n + 1 ↔ x ∈ Qs T A n ∧ T^[n + 1] x ∈ A := by
  classical
  unfold retTime
  split_ifs with h
  · rw [Nat.find_eq_iff]
    simp only [Qs, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, hA'⟩, hmin⟩
      refine ⟨fun k hk hkA => hmin (k + 1) (by omega) ⟨by omega, hkA⟩, hA'⟩
    · rintro ⟨hQ, hA'⟩
      refine ⟨⟨by omega, hA'⟩, fun m hm ⟨hm1, hmA⟩ => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact hQ k (by omega) hmA
  · constructor
    · intro h0
      exfalso
      revert h0
      simp
    · rintro ⟨_, hA'⟩
      exact absurd ⟨n + 1, by omega, hA'⟩ h

theorem measurable_retTime [MeasurableSpace X] (hTm : Measurable T) (hA : MeasurableSet A) :
    Measurable (retTime T A) := by
  refine measurable_to_countable' fun n => ?_
  cases n with
  | zero =>
    have : retTime T A ⁻¹' {0} = ⋂ k, (T^[k + 1]) ⁻¹' Aᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, retTime_eq_zero_iff, Set.mem_iInter,
        Set.mem_compl_iff]
    rw [this]
    exact MeasurableSet.iInter fun k => (hTm.iterate (k + 1)) hA.compl
  | succ n =>
    have : retTime T A ⁻¹' {n + 1} = Qs T A n ∩ (T^[n + 1]) ⁻¹' A := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, retTime_eq_succ_iff, Set.mem_inter_iff]
    rw [this]
    exact (measurableSet_Qs hTm hA n).inter ((hTm.iterate (n + 1)) hA)

/-- At a returning point $x$ of $A$, $x \in C_j \iff j < r_A(x)$. -/
theorem mem_Cs_iff (x : X) (hxA : x ∈ A) (hret : retTime T A x ≠ 0) (j : ℕ) :
    x ∈ Cs T A j ↔ j < retTime T A x := by
  obtain ⟨n, hn⟩ : ∃ n, retTime T A x = n + 1 := ⟨retTime T A x - 1, by omega⟩
  obtain ⟨hQ, hA'⟩ := (retTime_eq_succ_iff T A x n).1 hn
  rw [hn]
  simp only [Cs, Set.mem_inter_iff, hxA, true_and, Qs, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra hj
    exact h n (by omega) hA'
  · intro hj k hk
    exact hQ k (by omega)

/-! ### The form of the sums -/

/-- At a returning point of $A$, the partial sum of the indicators of $C_j$ is the sum up to the smaller of the return time and $n$. -/
theorem partial_sum_eq (F : X → ℝ) (x : X) (hxA : x ∈ A) (hret : retTime T A x ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.range n, (Cs T A j).indicator (fun y => F (T^[j] y)) x =
      ∑ j ∈ Finset.range (min n (retTime T A x)), F (T^[j] x) := by
  have h1 : ∀ j ∈ Finset.range n, (Cs T A j).indicator (fun y => F (T^[j] y)) x =
      if j < retTime T A x then F (T^[j] x) else 0 := by
    intro j _
    by_cases hj : j < retTime T A x
    · rw [Set.indicator_of_mem ((mem_Cs_iff T A x hxA hret j).2 hj), ite_eq_left hj]
    · rw [Set.indicator_of_notMem (fun h => hj ((mem_Cs_iff T A x hxA hret j).1 h)), ite_eq_right hj]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem abs_sum_le (F : X → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C) (x : X) (m : ℕ) :
    |∑ j ∈ Finset.range m, F (T^[j] x)| ≤ m * C := by
  calc |∑ j ∈ Finset.range m, F (T^[j] x)| ≤ ∑ j ∈ Finset.range m, |F (T^[j] x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range m, C := Finset.sum_le_sum fun j _ => hC _
    _ = m * C := by simp

/-! ### An identity for sums of indicators -/

theorem indicator_Cs_add_Ps (g : X → ℝ) (j : ℕ) (x : X) :
    (Cs T A j).indicator g x + (Ps T A j).indicator g x = (Qs T A j).indicator g x := by
  by_cases hx : x ∈ A <;> by_cases hq : x ∈ Qs T A j <;>
    simp [Cs, Ps, Set.indicator, hx, hq]

theorem indicator_Qs_succ (F : X → ℝ) (j : ℕ) (x : X) :
    (Qs T A (j + 1)).indicator (fun y => F (T^[j + 1] y)) x =
      (Ps T A j).indicator (fun y => F (T^[j] y)) (T x) := by
  rw [← preimage_Ps]
  by_cases hx : T x ∈ Ps T A j
  · rw [Set.indicator_of_mem (show x ∈ T ⁻¹' Ps T A j from hx), Set.indicator_of_mem hx,
      Function.iterate_succ_apply]
  · rw [Set.indicator_of_notMem (show x ∉ T ⁻¹' Ps T A j from hx), Set.indicator_of_notMem hx]

/-- The dominated convergence theorem (Mathlib's `MeasureTheory.tendsto_integral_of_dominated_convergence` is outside the import closure,
so the same 2-line proof is placed here). -/
theorem tendsto_integral_dct {α : Type*} [MeasurableSpace α] {μ : Measure α} {Fs : ℕ → α → ℝ} {f : α → ℝ}
    (bound : α → ℝ) (F_measurable : ∀ n, AEStronglyMeasurable (Fs n) μ) (bound_integrable : Integrable bound μ)
    (h_bound : ∀ n, ∀ᵐ a ∂μ, ‖Fs n a‖ ≤ bound a)
    (h_lim : ∀ᵐ a ∂μ, Tendsto (fun n => Fs n a) atTop (𝓝 (f a))) :
    Tendsto (fun n => ∫ a, Fs n a ∂μ) atTop (𝓝 (∫ a, f a ∂μ)) := by
  simp only [integral_eq_setToFun]
  exact tendsto_setToFun_of_dominated_convergence (dominatedFinMeasAdditive_weightedSMul μ)
    bound F_measurable bound_integrable h_bound h_lim

end UKAC

open UKAC in
/-- Kac's lemma (ergodic, the form not assuming invertibility, bounded integrand): if $\mu(A) > 0$, then integrating over $A$ the sum up to the first return
gives $\int F$. -/
theorem kac {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (hT : Ergodic T μ) (A : Set X) (hA : MeasurableSet A) (hA0 : 0 < μ A) (F : X → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ x, |F x| ≤ C) :
    Integrable (fun x => ∑ j ∈ Finset.range (retTime T A x), F (T^[j] x)) (μ.restrict A) ∧
      ∫ x in A, ∑ j ∈ Finset.range (retTime T A x), F (T^[j] x) ∂μ = ∫ x, F x ∂μ := by
  have hmp : MeasurePreserving T μ μ := hT.toMeasurePreserving
  have hTm : Measurable T := hmp.measurable
  obtain ⟨x0, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero hA0.ne'
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x0)
  -- Notation
  set h : ℕ → X → ℝ := fun j y => F (T^[j] y) with hh
  have hhm : ∀ j, Measurable (h j) := fun j => hF.comp (hTm.iterate j)
  have hhb : ∀ j y, ‖h j y‖ ≤ C := fun j y => by rw [Real.norm_eq_abs]; exact hC _
  have hint : ∀ (S : Set X), MeasurableSet S → ∀ j, Integrable (S.indicator (h j)) μ := by
    intro S hS j
    refine (integrable_const C).mono' ((hhm j).indicator hS).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]; exact hhb j y
    · rw [Set.indicator_of_notMem hy, norm_zero]; exact hC0
  -- The points never in A have measure 0
  have hZ0 : μ (Zs T A) = 0 := by
    have hZm := measurableSet_Zs hTm hA
    rcases hT.ae_empty_or_univ_of_ae_le_preimage hZm.nullMeasurableSet
        (Zs_subset_preimage T A).eventuallyLE with h0 | h1
    · exact ae_eq_empty.1 h0
    · exfalso
      have hc : μ (Zs T A)ᶜ = 0 := ae_eq_univ.1 h1
      have hsub : A ⊆ (Zs T A)ᶜ := fun x hx hz => hz 0 hx
      exact hA0.ne' (measure_mono_null hsub hc)
  -- Almost every point returns
  have hret : ∀ᵐ x ∂μ, retTime T A x ≠ 0 := by
    rw [ae_iff]
    have : {x | ¬retTime T A x ≠ 0} = T ⁻¹' Zs T A := by
      rw [preimage_Zs]
      ext x
      simp only [ne_eq, not_not, Set.mem_ofPred_eq, retTime_eq_zero_iff]
    rw [this, hmp.measure_preimage (measurableSet_Zs hTm hA).nullMeasurableSet]
    exact hZ0
  have hretA : ∀ᵐ x ∂μ.restrict A, x ∈ A ∧ retTime T A x ≠ 0 :=
    (ae_restrict_mem hA).and (ae_restrict_of_ae hret)
  -- Partial sums
  set g : ℕ → X → ℝ := fun n x => ∑ j ∈ Finset.range n, (Cs T A j).indicator (h j) x with hg
  have hgm : ∀ n, AEStronglyMeasurable (g n) (μ.restrict A) := fun n =>
    (Finset.measurable_sum _ fun j _ => (hhm j).indicator (measurableSet_Cs hTm hA j)).aestronglyMeasurable
  have hconv : ∀ᵐ x ∂μ.restrict A,
      Tendsto (fun n => g n x) atTop (𝓝 (∑ j ∈ Finset.range (retTime T A x), F (T^[j] x))) := by
    filter_upwards [hretA] with x ⟨hxA, hx0⟩
    refine tendsto_atTop_of_eventually_const (i₀ := retTime T A x) fun n hn => ?_
    simp only [hg, hh]
    rw [partial_sum_eq T A F x hxA hx0 n, min_eq_right hn]
  -- The bound
  set bnd : X → ℝ := fun x => C * (retTime T A x : ℝ) with hbnd
  have hbound : ∀ n, ∀ᵐ x ∂μ.restrict A, ‖g n x‖ ≤ bnd x := by
    intro n
    filter_upwards [hretA] with x ⟨hxA, hx0⟩
    simp only [hg, hh, hbnd]
    rw [partial_sum_eq T A F x hxA hx0 n, Real.norm_eq_abs]
    refine (abs_sum_le T F C hC x _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right n (retTime T A x)) hC0
  -- Sum of measures: ∑_{j<n} μ(C_j) + μ(Q_n) = 1
  have hmeasQ : ∀ n, ∑ j ∈ Finset.range n, μ (Cs T A j) + μ (Qs T A n) = 1 := by
    intro n
    induction n with
    | zero => simp [Qs_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← preimage_Ps, hmp.measure_preimage
        (measurableSet_Ps hTm hA n).nullMeasurableSet, add_assoc,
        ← measure_union (disjoint_Cs_Ps T A n) (measurableSet_Ps hTm hA n), Cs_union_Ps]
      exact ih
  have htsum : ∑' j, μ (Cs T A j) ≤ 1 := by
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    rw [← hmeasQ n]
    exact le_self_add
  -- The return time is integrable on A
  have hretInt : Integrable (fun x => (retTime T A x : ℝ)) (μ.restrict A) := by
    have hmeas : AEMeasurable (fun x => (retTime T A x : ENNReal)) (μ.restrict A) :=
      (measurable_from_nat.comp (measurable_retTime T A hTm hA)).aemeasurable
    have hle : ∫⁻ x in A, (retTime T A x : ENNReal) ∂μ ≤ 1 := by
      calc ∫⁻ x in A, (retTime T A x : ENNReal) ∂μ
          ≤ ∫⁻ x in A, ∑' j, (Cs T A j).indicator 1 x ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hA] with x hxA
            by_cases hx0 : retTime T A x = 0
            · rw [hx0]; simp
            · calc (retTime T A x : ENNReal) = ∑ j ∈ Finset.range (retTime T A x), (Cs T A j).indicator 1 x := by
                    rw [Finset.sum_congr rfl fun j hj => Set.indicator_of_mem
                      ((mem_Cs_iff T A x hxA hx0 j).2 (Finset.mem_range.1 hj)) (1 : X → ENNReal)]
                    simp
                _ ≤ ∑' j, (Cs T A j).indicator 1 x := ENNReal.sum_le_tsum _
        _ ≤ ∫⁻ x, ∑' j, (Cs T A j).indicator 1 x ∂μ := setLIntegral_le_lintegral _ _
        _ = ∑' j, μ (Cs T A j) := by
            rw [lintegral_tsum fun j => (measurable_one.indicator
              (measurableSet_Cs hTm hA j)).aemeasurable]
            congr 1
            ext j
            exact lintegral_indicator_one (measurableSet_Cs hTm hA j)
        _ ≤ 1 := htsum
    have := integrable_toReal_of_lintegral_ne_top hmeas (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
    simpa using this
  have hbi : Integrable bnd (μ.restrict A) := hretInt.const_mul C
  -- f is integrable
  have hfm := aestronglyMeasurable_of_tendsto_ae atTop hgm hconv
  have hfint : Integrable (fun x => ∑ j ∈ Finset.range (retTime T A x), F (T^[j] x)) (μ.restrict A) := by
    refine hbi.mono' hfm ?_
    filter_upwards [hretA] with x _
    rw [Real.norm_eq_abs]
    show _ ≤ C * (retTime T A x : ℝ)
    rw [mul_comm]
    exact abs_sum_le T F C hC x _
  refine ⟨hfint, ?_⟩
  -- Dominated convergence
  have hlim1 := tendsto_integral_dct bnd hgm hbi hbound hconv
  -- Telescoping the integrals of the partial sums
  set b : ℕ → ℝ := fun n => ∫ x, (Ps T A n).indicator (h n) x ∂μ with hb
  have hstep : ∀ j, ∫ x, (Cs T A (j + 1)).indicator (h (j + 1)) x ∂μ =
      b j - b (j + 1) := by
    intro j
    have e1 : ∫ x, (Cs T A (j + 1)).indicator (h (j + 1)) x ∂μ +
        ∫ x, (Ps T A (j + 1)).indicator (h (j + 1)) x ∂μ =
        ∫ x, (Ps T A j).indicator (h j) (T x) ∂μ := by
      rw [← integral_add (hint _ (measurableSet_Cs hTm hA _) _) (hint _ (measurableSet_Ps hTm hA _) _)]
      congr 1
      ext x
      rw [indicator_Cs_add_Ps]
      exact indicator_Qs_succ T A F j x
    have e2 : ∫ x, (Ps T A j).indicator (h j) (T x) ∂μ = b j := by
      have := integral_map (μ := μ) hTm.aemeasurable (f := (Ps T A j).indicator (h j))
        (by rw [hmp.map_eq]; exact ((hhm j).indicator (measurableSet_Ps hTm hA j)).aestronglyMeasurable)
      rw [hmp.map_eq] at this
      rw [← this]
    simp only [hb]
    linarith
  have hzero : ∫ x, (Cs T A 0).indicator (h 0) x ∂μ = ∫ x, F x ∂μ - b 0 := by
    have e : ∫ x, (Cs T A 0).indicator (h 0) x ∂μ + b 0 = ∫ x, F x ∂μ := by
      simp only [hb]
      rw [← integral_add (hint _ (measurableSet_Cs hTm hA _) _) (hint _ (measurableSet_Ps hTm hA _) _)]
      congr 1
      ext x
      rw [indicator_Cs_add_Ps, Qs_zero, Set.indicator_univ]
      simp [hh]
    linarith
  have htele : ∀ n, ∑ j ∈ Finset.range (n + 1), ∫ x, (Cs T A j).indicator (h j) x ∂μ =
      ∫ x, F x ∂μ - b n := by
    intro n
    induction n with
    | zero => simpa using hzero
    | succ n ih => rw [Finset.sum_range_succ, ih, hstep]; ring
  have hgint : ∀ n, ∫ x in A, g n x ∂μ = ∑ j ∈ Finset.range n, ∫ x, (Cs T A j).indicator (h j) x ∂μ := by
    intro n
    have hgI : Integrable (g n) μ :=
      integrable_finsetSum _ fun j _ => hint _ (measurableSet_Cs hTm hA j) j
    have hcompl : ∫ x, g n x ∂(μ.restrict Aᶜ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem hA.compl] with x hx
      simp only [hg, Pi.zero_apply]
      exact Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (fun h' => hx h'.1) _
    have hsplit := integral_add_measure (μ := μ.restrict A) (ν := μ.restrict Aᶜ)
      (hgI.mono_measure Measure.restrict_le_self) (hgI.mono_measure Measure.restrict_le_self)
    rw [Measure.restrict_add_restrict_compl hA, hcompl, add_zero] at hsplit
    rw [← hsplit]
    simp only [hg]
    exact integral_finsetSum _ fun j _ => hint _ (measurableSet_Cs hTm hA j) j
  -- b_n → 0 (dominated convergence with the constant bound C: a point that ever enters A is eventually outside P_n)
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have hZc : ∀ᵐ x ∂μ, x ∉ Zs T A := by
      rw [ae_iff]
      simpa using hZ0
    have hlimP : ∀ᵐ x ∂μ, Tendsto (fun n => (Ps T A n).indicator (h n) x) atTop (𝓝 0) := by
      filter_upwards [hZc] with x hx
      simp only [Zs, Set.mem_ofPred_eq, not_forall, not_not] at hx
      obtain ⟨k, hk⟩ := hx
      refine tendsto_atTop_of_eventually_const (i₀ := k) fun n hn => ?_
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨hxA, hQ⟩
      cases k with
      | zero => exact hxA (by simpa using hk)
      | succ k => exact hQ k (by omega) hk
    have hbnd' : ∀ n, ∀ᵐ x ∂μ, ‖(Ps T A n).indicator (h n) x‖ ≤ C := fun n =>
      Eventually.of_forall fun y => by
        by_cases hy : y ∈ Ps T A n
        · rw [Set.indicator_of_mem hy]; exact hhb n y
        · rw [Set.indicator_of_notMem hy, norm_zero]; exact hC0
    have := tendsto_integral_dct (fun _ => C)
      (fun n => ((hhm n).indicator (measurableSet_Ps hTm hA n)).aestronglyMeasurable)
      (integrable_const C) hbnd' hlimP
    simpa [hb] using this
  have hlim2 : Tendsto (fun n => ∫ x in A, g (n + 1) x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
    have : Tendsto (fun n => ∫ x, F x ∂μ - b n) atTop (𝓝 (∫ x, F x ∂μ - 0)) :=
      tendsto_const_nhds.sub hb0
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [hgint, htele]
  exact tendsto_nhds_unique (hlim1.comp (tendsto_add_atTop_nat 1)) hlim2

end Collatz.Buchi.R3.R5E
