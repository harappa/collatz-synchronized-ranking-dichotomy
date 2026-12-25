/-
The module `U_E4B` of `R3/R5E`: the core `e4_1_core` of `e4_1_stmt` and the conditional form
`e4_1_cond_thm`.

Steps 1–3 of `e4_1_stmt` in the written proof, on the time-reversed one-sided measure $\rho$. Route:
* For $\rho$, the set $B$ of "the partial sums $S_i = \sum_{j<i}\iota(\omega_j)$ are bounded above" is invariant under $S$, so by ergodicity
  $\rho(B) = 0$ (the conclusion) or $\rho(B^c) = 0$. We derive a contradiction from the latter.
* Step 1: $m := \sup_iS_i$ (the real supremum; on $B$ the maximum is attained, $m \ge 0$) satisfies $\iota_0 + m \circ S \le m$, so
  by the coboundary lemma (`coboundary`) and $\int\iota_0\,d\rho = \int\iota_0\,d\nu = 0$ (`rev_integral_cls`), almost everywhere
  $m = \iota_0 + m\circ S$.
* Step 2: at a time $i$ where the maximum is attained, $m(S^i\omega) = 0$, so $\rho(m = 0) > 0$, and for some class $c$,
  $A := \{\omega_0 = c,\ m(S\omega) = 0\}$ has positive measure.
* Step 3: applying Kac's lemma (`kac`) to $F := f\circ S$ gives $\int_A\sum_{j<r_A}F\circ S^j\,d\rho = \int f\,d\nu = \log\gamma = 0$
  (in $\mathcal O$, $\gamma = 1$: `r5I_O` of `R5A`). Together with Poincaré recurrence (`recur_of_kac`: obtained by applying Kac's lemma with $F \equiv 1$;
  `Dynamics/Ergodic/Conservative` is not in the import closure), there is a point $\omega \in A$ that returns and has sum $\ge 0$.
  With $r := r_A(\omega)$, the cylinder of the word $(\omega_r, \ldots, \omega_0)$ has positive $\nu$-weight (`IsRev`), so a positive integer $x$
  follows it. The level of $x$ is $\iota_l(x) = m(S^{r+1-l}\omega) - m(S^{r+1}\omega) = m(S^{r+1-l}\omega) \ge 0$, the class returns to $c$, and
  $\log\lambda_r(x) = \sum_{j<r}F(S^j\omega) \ge 0$. This is a neutral loop or an expanding loop, contradicting the definition of $\mathcal O$.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_E4A
import CollatzProof.Buchi.R3.R5E.U_REV2
import CollatzProof.Buchi.R3.R5E.U_KAC
import CollatzProof.Buchi.R3.R5E.U_COB
import CollatzProof.Buchi.R3.R5E.U_ST
import CollatzProof.Buchi.R3.R5A.U_U13

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UE4B

/-! ### Basics of the sequence space -/

theorem shift_iter_apply {α : Type*} (ω : ℕ → α) (n j : ℕ) : (shiftSeq^[n] ω) j = ω (j + n) := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    show ω (j + n + 1) = ω (j + (n + 1))
    rw [Nat.add_assoc]

theorem measurable_shift {n : ℕ} : Measurable (shiftSeq : (ℕ → Fin n) → (ℕ → Fin n)) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (i + 1))

theorem measurable_coordFun {n : ℕ} {β : Type*} [MeasurableSpace β] (g : Fin n → β) (i : ℕ) :
    Measurable (fun ω : ℕ → Fin n => g (ω i)) :=
  (measurable_from_top : Measurable g).comp (measurable_pi_apply i)

/-- Almost everywhere, every initial cylinder of every length has positive measure (there are countably many cylinders of measure 0). -/
theorem ae_cyl_pos {n : ℕ} (ρ : Measure (ℕ → Fin n)) :
    ∀ᵐ ω ∂ρ, ∀ L, 0 < ρ {ω' | ∀ i < L, ω' i = ω i} := by
  rw [ae_all_iff]
  intro L
  have key : {ω : ℕ → Fin n | ¬ 0 < ρ {ω' | ∀ i < L, ω' i = ω i}} ⊆
      ⋃ u : Fin L → Fin n, {ω | (∀ i : Fin L, ω i = u i) ∧ ρ {ω' | ∀ i : Fin L, ω' i = u i} = 0} := by
    intro ω hω
    simp only [Set.mem_iUnion]
    refine ⟨fun i => ω i, fun i => rfl, ?_⟩
    have hset : {ω' : ℕ → Fin n | ∀ i : Fin L, ω' i = ω i} = {ω' | ∀ i < L, ω' i = ω i} := by
      ext ω'
      constructor
      · intro h i hi
        exact h ⟨i, hi⟩
      · intro h i
        exact h i i.2
    rw [hset]
    simpa using hω
  rw [ae_iff]
  refine measure_mono_null key (measure_iUnion_null fun u => ?_)
  by_cases h : ρ {ω' : ℕ → Fin n | ∀ i : Fin L, ω' i = u i} = 0
  · exact measure_mono_null (fun ω hω => hω.1) h
  · have : {ω : ℕ → Fin n | (∀ i : Fin L, ω i = u i) ∧ ρ {ω' | ∀ i : Fin L, ω' i = u i} = 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h'
      exact h h'
    rw [this, measure_empty]

/-- Properties of the first return time. -/
theorem retTime_spec {X : Type*} (T : X → X) (A : Set X) (x : X) (h : ∃ r, 1 ≤ r ∧ T^[r] x ∈ A) :
    1 ≤ retTime T A x ∧ T^[retTime T A x] x ∈ A := by
  classical
  unfold retTime
  rw [dite_eq_left h]
  convert Nat.find_spec h

theorem false_of_ae_false {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (h : ∀ᵐ _x ∂μ, False) : False := by
  rw [ae_iff] at h
  simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at h
  exact one_ne_zero h

/-- Poincaré recurrence (obtained by applying Kac's lemma `kac` with the constant 1, so as not to import `Dynamics/Ergodic/Conservative`):
almost every $x \in A$ returns to $A$. -/
theorem recur_of_kac {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (hT : Ergodic T μ) (hTm : Measurable T) (A : Set X) (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, x ∈ A → ∃ r, 1 ≤ r ∧ T^[r] x ∈ A := by
  classical
  set A' : Set X := A ∩ {x | ∀ r, 1 ≤ r → T^[r] x ∉ A} with hA'def
  have hA'm : MeasurableSet A' := by
    refine hA.inter ?_
    have : {x | ∀ r, 1 ≤ r → T^[r] x ∉ A} = ⋂ r, ⋂ (_ : 1 ≤ r), (T^[r]) ⁻¹' Aᶜ := by
      ext x
      simp
    rw [this]
    exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => (hTm.iterate r) hA.compl
  by_cases h0 : μ A' = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx hxA
    by_contra hcon
    push Not at hcon
    exact hx ⟨hxA, fun r hr => hcon r hr⟩
  · exfalso
    have hpos : 0 < μ A' := pos_iff_ne_zero.mpr h0
    obtain ⟨-, hK⟩ := kac μ T hT A' hA'm hpos (fun _ => (1 : ℝ)) measurable_const 1 (fun _ => by simp)
    have hzero : ∫ x in A', ∑ j ∈ Finset.range (retTime T A' x), (fun _ => (1 : ℝ)) (T^[j] x) ∂μ =
        ∫ x in A', (0 : ℝ) ∂μ := by
      refine integral_congr_ae ((ae_restrict_iff' hA'm).mpr (Eventually.of_forall fun x hx => ?_))
      have hnr : ¬ ∃ r, 1 ≤ r ∧ T^[r] x ∈ A' := fun ⟨r, hr, hrA⟩ => hx.2 r hr hrA.1
      show ∑ j ∈ Finset.range (retTime T A' x), (fun _ => (1 : ℝ)) (T^[j] x) = 0
      unfold retTime
      rw [dite_eq_right hnr]
      simp
    rw [hzero, integral_zero] at hK
    simp at hK

/-! ### Partial sums and their supremum -/

variable {p K M' : ℕ}

theorem levSeq_zero (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) : levSeq G ω 0 = 0 := by
  simp [levSeq]

theorem levSeq_succ (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) (i : ℕ) :
    levSeq G ω (i + 1) = levSeq G ω i + G.iota (ω i) := by
  simp [levSeq, Finset.sum_range_succ]

theorem levSeq_shift (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) (i : ℕ) :
    levSeq G ω (i + 1) = G.iota (ω 0) + levSeq G (shiftSeq ω) i := by
  unfold levSeq
  rw [Finset.sum_range_succ']
  simp only [shiftSeq]
  ring

/-- The partial sums are bounded above (real form). -/
def Bd (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) : Prop :=
  BddAbove (Set.range fun i => (levSeq G ω i : ℝ))

/-- The supremum of the partial sums $m(\omega) = \sup_i S_i(\omega)$ (0 if unbounded: the convention for the real supremum). -/
noncomputable def topR (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) : ℝ := ⨆ i, (levSeq G ω i : ℝ)

theorem bd_shift_iff (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) : Bd G (shiftSeq ω) ↔ Bd G ω := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨max 0 (b + G.iota (ω 0)), ?_⟩
    rintro _ ⟨i, rfl⟩
    cases i with
    | zero => simp [levSeq_zero]
    | succ i =>
      have := hb ⟨i, rfl⟩
      simp only at this
      simp only
      rw [levSeq_shift]
      push_cast
      exact le_max_of_le_right (by linarith)
  · rintro ⟨b, hb⟩
    refine ⟨b - G.iota (ω 0), ?_⟩
    rintro _ ⟨i, rfl⟩
    have := hb ⟨i + 1, rfl⟩
    simp only at this
    rw [levSeq_shift] at this
    push_cast at this
    simp only
    linarith

theorem le_topR {G : P2Map p K M'} {ω : ℕ → Fin (p ^ K * M')} (h : Bd G ω) (i : ℕ) :
    (levSeq G ω i : ℝ) ≤ topR G ω :=
  le_ciSup h i

theorem topR_nonneg (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) : 0 ≤ topR G ω := by
  by_cases h : Bd G ω
  · have := le_topR h 0
    simpa [levSeq_zero] using this
  · unfold topR
    rw [Real.iSup_of_not_bddAbove h]

theorem topR_attained {G : P2Map p K M'} {ω : ℕ → Fin (p ^ K * M')} (h : Bd G ω) :
    ∃ i, (levSeq G ω i : ℝ) = topR G ω := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨ub, ⟨i0, hi0⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ i, levSeq G ω i = z)
    ⟨⌈b⌉, by
      rintro z ⟨i, rfl⟩
      have h1 : (levSeq G ω i : ℝ) ≤ b := hb ⟨i, rfl⟩
      exact Int.cast_le.mp (h1.trans (Int.le_ceil b))⟩
    ⟨0, 0, levSeq_zero G ω⟩
  refine ⟨i0, le_antisymm (le_ciSup ⟨b, hb⟩ i0) ?_⟩
  apply ciSup_le
  intro i
  rw [hi0]
  exact_mod_cast hmax _ ⟨i, rfl⟩

theorem topR_shift_le {G : P2Map p K M'} {ω : ℕ → Fin (p ^ K * M')} (h : Bd G ω) :
    (G.iota (ω 0) : ℝ) + topR G (shiftSeq ω) ≤ topR G ω := by
  have hs : Bd G (shiftSeq ω) := (bd_shift_iff G ω).mpr h
  obtain ⟨i, hi⟩ := topR_attained hs
  rw [← hi]
  have := le_topR h (i + 1)
  rw [levSeq_shift] at this
  push_cast at this
  exact this

theorem measurable_levR (G : P2Map p K M') (i : ℕ) :
    Measurable (fun ω : ℕ → Fin (p ^ K * M') => (levSeq G ω i : ℝ)) := by
  have : (fun ω : ℕ → Fin (p ^ K * M') => (levSeq G ω i : ℝ)) =
      fun ω => ∑ j ∈ Finset.range i, (G.iota (ω j) : ℝ) := by
    funext ω
    simp [levSeq]
  rw [this]
  exact Finset.measurable_sum _ fun j _ => measurable_coordFun (fun s => (G.iota s : ℝ)) j

theorem measurable_topR (G : P2Map p K M') : Measurable (topR G) :=
  Measurable.iSup fun i => measurable_levR G i

theorem measurableSet_bd (G : P2Map p K M') : MeasurableSet {ω | Bd G ω} :=
  measurableSet_bddAbove_range fun i => measurable_levR G i

theorem topR_iter {G : P2Map p K M'} {ω : ℕ → Fin (p ^ K * M')}
    (hc : ∀ n, topR G (shiftSeq^[n] ω) = (G.iota (ω n) : ℝ) + topR G (shiftSeq^[n + 1] ω)) (i : ℕ) :
    topR G ω = (levSeq G ω i : ℝ) + topR G (shiftSeq^[i] ω) := by
  induction i with
  | zero => simp [levSeq_zero]
  | succ i ih =>
    rw [ih, hc i, levSeq_succ]
    push_cast
    ring

/-- The level of the reversed word: $\sum_{j<l}\iota(\omega_{r-j}) = m(S^{r+1-l}\omega) - m(S^{r+1}\omega)$ ($l \le r+1$). -/
theorem rev_sum {G : P2Map p K M'} {ω : ℕ → Fin (p ^ K * M')}
    (hc : ∀ n, topR G (shiftSeq^[n] ω) = (G.iota (ω n) : ℝ) + topR G (shiftSeq^[n + 1] ω)) (r l : ℕ)
    (hl : l ≤ r + 1) :
    ∑ j ∈ Finset.range l, (G.iota (ω (r - j)) : ℝ) =
      topR G (shiftSeq^[r + 1 - l] ω) - topR G (shiftSeq^[r + 1] ω) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 : r + 1 - l = (r - l) + 1 := by omega
    have h2 : r + 1 - (l + 1) = r - l := by omega
    rw [h1, h2, hc (r - l)]
    ring

/-! ### The main contradiction -/

/-- Step 1: the coboundary form. If the partial sums are bounded almost everywhere and $\int\iota_0\,d\rho = 0$, then almost everywhere, for every $n$,
$m(S^n\omega) = \iota(\omega_n) + m(S^{n+1}\omega)$. -/
theorem cocycle_ae (G : P2Map p K M') (ρ : Measure (ℕ → Fin (p ^ K * M'))) [IsProbabilityMeasure ρ]
    (hmp : MeasurePreserving shiftSeq ρ ρ) (hB : ∀ᵐ ω ∂ρ, Bd G ω)
    (hιρ : ∫ ω, (G.iota (ω 0) : ℝ) ∂ρ = 0) :
    ∀ᵐ ω ∂ρ, ∀ n, topR G (shiftSeq^[n] ω) = (G.iota (ω n) : ℝ) + topR G (shiftSeq^[n + 1] ω) := by
  set Cι : ℝ := ∑ s : Fin (p ^ K * M'), |(G.iota s : ℝ)| with hCιdef
  have hCι : ∀ s, |(G.iota s : ℝ)| ≤ Cι := fun s =>
    Finset.single_le_sum (f := fun s => |(G.iota s : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  have hιint : Integrable (fun ω : ℕ → Fin (p ^ K * M') => (G.iota (ω 0) : ℝ)) ρ :=
    (integrable_const Cι).mono' (measurable_coordFun (fun s => (G.iota s : ℝ)) 0).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hCι _)
  have hTm : Measurable (fun ω => topR G (shiftSeq ω)) := (measurable_topR G).comp measurable_shift
  have hpos : Integrable (fun ω => max (topR G (shiftSeq ω) - topR G ω) 0) ρ := by
    refine (integrable_const Cι).mono' ((hTm.sub (measurable_topR G)).max measurable_const).aestronglyMeasurable ?_
    filter_upwards [hB] with ω hω
    have h1 := topR_shift_le hω
    have h2 := hCι (ω 0)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have h3 := neg_abs_le ((G.iota (ω 0) : ℝ))
    exact max_le (by linarith) (le_trans (abs_nonneg _) h2)
  obtain ⟨hint, hint0⟩ := coboundary ρ shiftSeq hmp (topR G) (measurable_topR G) hpos
  have hDint : Integrable (fun ω => topR G ω - (G.iota (ω 0) : ℝ) - topR G (shiftSeq ω)) ρ := by
    have := (hint.neg).sub hιint
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  have hDnn : 0 ≤ᵐ[ρ] fun ω => topR G ω - (G.iota (ω 0) : ℝ) - topR G (shiftSeq ω) := by
    filter_upwards [hB] with ω hω
    have := topR_shift_le hω
    simp only [Pi.zero_apply]
    linarith
  have hDi : ∫ ω, (topR G ω - (G.iota (ω 0) : ℝ) - topR G (shiftSeq ω)) ∂ρ = 0 := by
    have : (fun ω => topR G ω - (G.iota (ω 0) : ℝ) - topR G (shiftSeq ω)) =
        fun ω => -(topR G (shiftSeq ω) - topR G ω) - (G.iota (ω 0) : ℝ) := by
      funext ω
      ring
    have hneg : Integrable (fun ω => -(topR G (shiftSeq ω) - topR G ω)) ρ := hint.neg
    rw [this, integral_sub hneg hιint, integral_neg, hint0, hιρ]
    simp
  have hD := (integral_eq_zero_iff_of_nonneg_ae hDnn hDint).mp hDi
  have hcoc1 : ∀ᵐ ω ∂ρ, topR G ω = (G.iota (ω 0) : ℝ) + topR G (shiftSeq ω) := by
    filter_upwards [hD] with ω hω
    simp only [Pi.zero_apply] at hω
    linarith
  rw [ae_all_iff]
  intro n
  have := (hmp.iterate n).quasiMeasurePreserving.ae hcoc1
  filter_upwards [this] with ω hω
  rw [shift_iter_apply, Nat.zero_add, ← Function.iterate_succ_apply' shiftSeq n ω] at hω
  exact hω

/-- Steps 2, 3: if the partial sums are bounded $\rho$-almost everywhere, a contradiction ($\mathcal O$ would have a neutral loop or an expanding loop). -/
theorem bounded_false (G : P2Map p K M') (ν ρ : Measure (ℕ → Fin (p ^ K * M')))
    [IsProbabilityMeasure ρ] (hO : G.InO) (hνinv : IsInvOn G ν)
    (hf : ∫ ω, fval G ω ∂ν = Real.log G.gam) (hι : ∫ ω, (G.iota (ω 0) : ℝ) ∂ν = 0)
    (hρ : Ergodic shiftSeq ρ) (hr : IsRev ν ρ) (hB : ∀ᵐ ω ∂ρ, Bd G ω) : False := by
  have : IsProbabilityMeasure ν := hνinv.1
  have hmp : MeasurePreserving shiftSeq ρ ρ := hρ.toMeasurePreserving
  have hgam : G.gam = 1 := r5I_O p K M' G hO
  have hιρ : ∫ ω, (G.iota (ω 0) : ℝ) ∂ρ = 0 := by
    rw [rev_integral_cls ν ρ hr (fun s => (G.iota s : ℝ))]
    exact hι
  have hcoc := cocycle_ae G ρ hmp hB hιρ
  -- Step 2: $\rho(m = 0) > 0$, and for some class $c$, $A$ has positive measure
  set Z : Set (ℕ → Fin (p ^ K * M')) := topR G ⁻¹' {0} with hZdef
  have hZm : MeasurableSet Z := measurable_topR G (measurableSet_singleton 0)
  have hZ : 0 < ρ Z := by
    by_contra hcon
    have h0 : ρ Z = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hcon)
    have hU : ρ (⋃ i, shiftSeq^[i] ⁻¹' Z) = 0 :=
      measure_iUnion_null fun i => by
        rw [(hmp.iterate i).measure_preimage hZm.nullMeasurableSet]
        exact h0
    have hall : ∀ᵐ ω ∂ρ, ω ∈ ⋃ i, shiftSeq^[i] ⁻¹' Z := by
      filter_upwards [hB, hcoc] with ω hω hc
      obtain ⟨i, hi⟩ := topR_attained hω
      have := topR_iter hc i
      simp only [Set.mem_iUnion, Set.mem_preimage, hZdef, Set.mem_singleton_iff]
      exact ⟨i, by linarith⟩
    exact false_of_ae_false ρ (by
      filter_upwards [hall, measure_eq_zero_iff_ae_notMem.mp hU] with ω h1 h2 using h2 h1)
  have hZS : 0 < ρ (shiftSeq ⁻¹' Z) := by
    rw [hmp.measure_preimage hZm.nullMeasurableSet]
    exact hZ
  obtain ⟨c, hc⟩ : ∃ c : Fin (p ^ K * M'), 0 < ρ ({ω | ω 0 = c} ∩ shiftSeq ⁻¹' Z) := by
    by_contra hcon
    push Not at hcon
    have hsub : shiftSeq ⁻¹' Z ⊆ ⋃ c : Fin (p ^ K * M'), ({ω | ω 0 = c} ∩ shiftSeq ⁻¹' Z) :=
      fun ω hω => Set.mem_iUnion.mpr ⟨ω 0, rfl, hω⟩
    have := measure_mono_null hsub (measure_iUnion_null fun c => nonpos_iff_eq_zero.mp (hcon c))
    rw [this] at hZS
    exact lt_irrefl _ hZS
  -- Step 3: Kac's lemma and Poincaré recurrence
  set A : Set (ℕ → Fin (p ^ K * M')) := {ω | ω 0 = c} ∩ shiftSeq ⁻¹' Z with hAdef
  have hAm : MeasurableSet A := by
    have h1 : MeasurableSet {ω : ℕ → Fin (p ^ K * M') | ω 0 = c} :=
      (measurable_pi_apply 0 : Measurable fun ω : ℕ → Fin (p ^ K * M') => ω 0) (measurableSet_singleton c)
    exact h1.inter (measurable_shift hZm)
  set F : (ℕ → Fin (p ^ K * M')) → ℝ := fun ω => Real.log ((G.slope (ω 1) : ℚ) : ℝ) with hFdef
  have hFm : Measurable F := measurable_coordFun (fun s => Real.log ((G.slope s : ℚ) : ℝ)) 1
  set Cf : ℝ := ∑ s : Fin (p ^ K * M'), |Real.log ((G.slope s : ℚ) : ℝ)| with hCfdef
  have hCf : ∀ ω, |F ω| ≤ Cf := fun ω =>
    Finset.single_le_sum (f := fun s => |Real.log ((G.slope s : ℚ) : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (ω 1))
  obtain ⟨hKint, hKac⟩ := kac ρ shiftSeq hρ A hAm hc F hFm Cf hCf
  have hFint : ∫ ω, F ω ∂ρ = 0 := by
    have hfm : Measurable (fval G) := measurable_coordFun (fun s => Real.log ((G.slope s : ℚ) : ℝ)) 0
    have h1 : ∫ ω, F ω ∂ρ = ∫ ω, fval G ω ∂ρ := by
      have : F = fun ω => fval G (shiftSeq ω) := rfl
      rw [this, ← integral_map measurable_shift.aemeasurable hfm.aestronglyMeasurable, hmp.map_eq]
    rw [h1]
    have h2 := rev_integral_cls ν ρ hr (fun s => Real.log ((G.slope s : ℚ) : ℝ))
    exact h2.trans (hf.trans (by rw [hgam, Real.log_one]))
  have hrec : ∀ᵐ ω ∂ρ, ω ∈ A → ∃ r, 1 ≤ r ∧ shiftSeq^[r] ω ∈ A :=
    recur_of_kac ρ shiftSeq hρ measurable_shift A hAm
  have hcyl := ae_cyl_pos ρ
  obtain ⟨ω, hωA, hωc, hωcyl, hωrec, hωsum⟩ : ∃ ω, ω ∈ A ∧
      (∀ n, topR G (shiftSeq^[n] ω) = (G.iota (ω n) : ℝ) + topR G (shiftSeq^[n + 1] ω)) ∧
      (∀ L, 0 < ρ {ω' | ∀ i < L, ω' i = ω i}) ∧ (∃ r, 1 ≤ r ∧ shiftSeq^[r] ω ∈ A) ∧
      0 ≤ ∑ j ∈ Finset.range (retTime shiftSeq A ω), F (shiftSeq^[j] ω) := by
    by_contra hcon
    have hneg : ∀ᵐ ω ∂ρ.restrict A,
        ∑ j ∈ Finset.range (retTime shiftSeq A ω), F (shiftSeq^[j] ω) < 0 := by
      rw [ae_restrict_iff' hAm]
      filter_upwards [hcoc, hcyl, hrec] with ω h2 h3 h4 hA
      by_contra hn
      push Not at hn
      exact hcon ⟨ω, hA, h2, h3, h4 hA, hn⟩
    have hnn : 0 ≤ᵐ[ρ.restrict A]
        fun ω => -∑ j ∈ Finset.range (retTime shiftSeq A ω), F (shiftSeq^[j] ω) := by
      filter_upwards [hneg] with ω h
      simp only [Pi.zero_apply]
      linarith
    have hKneg : Integrable
        (fun ω => -∑ j ∈ Finset.range (retTime shiftSeq A ω), F (shiftSeq^[j] ω)) (ρ.restrict A) :=
      hKint.neg
    have hz : ∫ ω, -∑ j ∈ Finset.range (retTime shiftSeq A ω), F (shiftSeq^[j] ω) ∂ρ.restrict A = 0 := by
      rw [integral_neg, hKac, hFint, neg_zero]
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn hKneg).mp hz
    have hF0 : ∀ᵐ ω ∂ρ.restrict A, False := by
      filter_upwards [h0, hneg] with ω h1 h2
      simp only [Pi.zero_apply] at h1
      linarith
    rw [ae_iff] at hF0
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hF0
    exact hc.ne' hF0
  -- Extracting the word
  obtain ⟨hr1, hrA⟩ := retTime_spec shiftSeq A ω hωrec
  generalize hrdef : retTime shiftSeq A ω = r at hr1 hrA hωsum
  have hωr : ω r = c := by
    have h : (shiftSeq^[r] ω) 0 = c := hrA.1
    rw [shift_iter_apply, Nat.zero_add] at h
    exact h
  have hω0 : ω 0 = c := hωA.1
  have hTr : topR G (shiftSeq^[r + 1] ω) = 0 := by
    have h : topR G (shiftSeq (shiftSeq^[r] ω)) = 0 := hrA.2
    rwa [← Function.iterate_succ_apply' shiftSeq r ω] at h
  have hcylr := hωcyl (r + 1)
  rw [hr (r + 1) ω] at hcylr
  obtain ⟨ω', hω'cyl, hω'S⟩ : ∃ ω', (∀ i < r + 1, ω' i = ω (r + 1 - 1 - i)) ∧ InSigma G ω' := by
    by_contra hcon
    push Not at hcon
    have hsub : {ω' : ℕ → Fin (p ^ K * M') | ∀ i < r + 1, ω' i = ω (r + 1 - 1 - i)} ⊆ (SigmaSet G)ᶜ :=
      fun ω' h => hcon ω' h
    have := measure_mono_null hsub hνinv.2.2
    rw [this] at hcylr
    exact lt_irrefl _ hcylr
  obtain ⟨x, hx1, hxo⟩ := hω'S (r + 1)
  have hxω : ∀ l < r + 1, G.cls (G.step^[l] x) = ω (r - l) := by
    intro l hl
    have h1 : orb G x l = ω' l := hxo l hl
    rw [hω'cyl l hl] at h1
    have h2 : r + 1 - 1 - l = r - l := by omega
    rw [h2] at h1
    exact h1
  -- The level is nonnegative
  have hlev : ∀ l, 1 ≤ l → l ≤ r → 0 ≤ G.lev x l := by
    intro l _ hl
    have hsum : G.lev x l = ∑ j ∈ Finset.range l, G.iota (ω (r - j)) := by
      unfold P2Map.lev
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hxω j (by rw [Finset.mem_range] at hj; omega)]
    rw [hsum]
    have h1 := rev_sum hωc r l (by omega)
    rw [hTr, sub_zero] at h1
    have h2 := topR_nonneg G (shiftSeq^[r + 1 - l] ω)
    have h3 : (0 : ℝ) ≤ ((∑ j ∈ Finset.range l, G.iota (ω (r - j)) : ℤ) : ℝ) := by
      push_cast
      rw [h1]
      exact h2
    exact_mod_cast h3
  -- The class returns
  have hcls : G.cls (G.step^[r] x) = G.cls x := by
    have h1 := hxω r (by omega)
    have h2 := hxω 0 (by omega)
    rw [Nat.sub_self] at h1
    rw [Nat.sub_zero] at h2
    rw [h1, hω0, ← hωr]
    exact h2.symm
  -- The slopes are at least 1
  have hslope : ∀ s, (0 : ℚ) < G.slope s := fun s => by
    unfold P2Map.slope
    have hA := (G.G1 s).1
    have hd := (G.F2 s).1
    apply div_pos
    · exact_mod_cast (show 0 < (G.br s).A by omega)
    · exact_mod_cast (show 0 < (G.br s).d by omega)
  have hlamr : G.lam x r = ∏ j ∈ Finset.range r, G.slope (ω (r - j)) := by
    unfold P2Map.lam
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hxω j (by rw [Finset.mem_range] at hj; omega)]
  have hlpos : (0 : ℝ) < ((G.lam x r : ℚ) : ℝ) := by
    rw [hlamr, Rat.cast_prod]
    exact Finset.prod_pos fun j _ => by exact_mod_cast hslope _
  have hsumeq : ∑ j ∈ Finset.range r, Real.log ((G.slope (ω (r - j)) : ℚ) : ℝ) =
      ∑ j ∈ Finset.range r, F (shiftSeq^[j] ω) := by
    refine Eq.trans ?_ (Finset.sum_range_reflect (fun j => F (shiftSeq^[j] ω)) r)
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    show _ = Real.log ((G.slope ((shiftSeq^[r - 1 - j] ω) 1) : ℚ) : ℝ)
    rw [shift_iter_apply, show 1 + (r - 1 - j) = r - j by omega]
  have hlog : 0 ≤ Real.log ((G.lam x r : ℚ) : ℝ) := by
    rw [hlamr, Rat.cast_prod, Real.log_prod (fun j _ => (Rat.cast_pos.mpr (hslope _)).ne'), hsumeq]
    exact hωsum
  have hlam : 1 ≤ G.lam x r := by
    have := (Real.log_nonneg_iff hlpos).mp hlog
    exact_mod_cast this
  have hloop : G.NonnegLoopAt x r := ⟨hr1, hlev, hcls⟩
  rcases lt_or_eq_of_le hlam with h | h
  · exact hO.2.2.2.1 ⟨x, r, hx1, hloop, h⟩
  · exact hO.2.2.1 ⟨x, r, hx1, hloop, h.symm⟩

end UE4B

open UE4B

/-- The core of `e4_1_stmt` (Steps 1–3 of the written proof, on the reversed measure): if $g \in \mathcal O$, $\nu$ is an ergodic maximizing measure with
$\int f\,d\nu = \log\gamma$ and $\int\iota\,d\nu = 0$, then $\sup_i\sum_{j<i}\iota = +\infty$ $\rho$-almost everywhere. -/
theorem e4_1_core {p K M' : ℕ} (G : P2Map p K M') (ν ρ : Measure (ℕ → Fin (p ^ K * M')))
    [IsProbabilityMeasure ρ] (hO : G.InO) (hν : IsErgMax G ν)
    (hf : ∫ ω, fval G ω ∂ν = Real.log G.gam) (hι : ∫ ω, (G.iota (ω 0) : ℝ) ∂ν = 0)
    (hρ : Ergodic shiftSeq ρ) (hr : IsRev ν ρ) :
    ∀ᵐ ω ∂ρ, ∀ k : ℕ, ∃ i, (k : ℤ) < ∑ j ∈ Finset.range i, G.iota (ω j) := by
  have hinv : shiftSeq ⁻¹' {ω | Bd G ω} = {ω | Bd G ω} := by
    ext ω
    exact bd_shift_iff G ω
  rcases hρ.measure_self_or_compl_eq_zero (measurableSet_bd G) hinv with h0 | h1
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with ω hω k
    by_contra hcon
    push Not at hcon
    refine hω ⟨(k : ℝ), ?_⟩
    rintro _ ⟨i, rfl⟩
    show (levSeq G ω i : ℝ) ≤ (k : ℝ)
    have := hcon i
    unfold levSeq
    exact_mod_cast this
  · exfalso
    have hB : ∀ᵐ ω ∂ρ, Bd G ω := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with ω hω
      simpa using hω
    exact bounded_false G ν ρ hO hν.1 hf hι hρ hr hB

theorem e4_1_cond_thm : e4_1_cond_stmt := by
  intro hF hH p K M' G ν hO hν k
  have : IsProbabilityMeasure ν := hν.1.1
  obtain ⟨ρ, hρP, hρmp, hr⟩ := rev_exists ν hν.1.2.1
  have := hρP
  have hρe : Ergodic shiftSeq ρ := rev_ergodic ν ρ hν.2.1 hρmp hr
  have hf := (hF p K M' G).2.2 ν hν
  have hι := hH p K M' G ν hO hν
  exact e4_1_reduce G ν ρ hr (e4_1_core G ν ρ hO hν hf hι hρe hr) k

end Collatz.Buchi.R3.R5E
