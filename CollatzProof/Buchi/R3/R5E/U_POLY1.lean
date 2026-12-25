/-
The module `U_POLY1` of `R3/R5E`.

The counterpart in the written proof: the second half of `e2_1_stmt` (a route without lifting). Uses only Dirac measures and finite sums.
* `invOn_periodic`: the uniform measure $\nu := L^{-1}\sum_{j<L}\delta_{S^jw}$ on the orbit of a point $w \in \Sigma_g$ of period $L$. Total
  mass 1 from the number of terms; invariance from periodicity (rotation of the sum by $S^Lw = w$); zero outside $\Sigma_g$ ($S^jw \in \Sigma_g$:
  $g^j(x)$ for a positive integer $x$ following a long head of $w$); frequencies $\nu([s]) = L^{-1}\#\{j < L \mid w_j = s\}$.
  Singletons of the space `ℕ → Fin n` are measurable, so the value of a Dirac measure on any set is an indicator (`Measure.dirac_apply`).
* `freqSet_convex`: the convex combination $\mathrm{ofReal}(a)\nu_1 + \mathrm{ofReal}(b)\nu_2$ of two measures.
* `uSet_polytope`: $\mathcal U$ is the image of the set of frequencies under the linear map $\varphi \mapsto (i \mapsto \sum_s\varphi_s\phi_s(i))$, and linear
  maps commute with convex hulls (`IsLinearMap.image_convexHull`). The coordinates of the images of the vertices are sums of products of rationals and integers.
* `wordFreq_rat`: count / length.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_ST

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UPOLY1

open scoped ENNReal

variable {p K M' : ℕ}

/-- Coordinates of $S^jw$: $(S^jw)_n = w_{n+j}$. -/
lemma shift_iter_apply {α : Type*} (w : ℕ → α) (j n : ℕ) : (shiftSeq^[j] w) n = w (n + j) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    show (shiftSeq^[j] w) (n + 1) = w (n + (j + 1))
    rw [ih, Nat.add_right_comm, Nat.add_assoc]

/-- A sequence of period $L$ is fixed by $S^L$. -/
lemma shift_iter_period {α : Type*} (w : ℕ → α) (L : ℕ) (hper : ∀ n, w (n + L) = w n) :
    shiftSeq^[L] w = w :=
  funext fun n => by rw [shift_iter_apply, hper]

/-- $\Sigma_g$ is closed under $S^j$ ($g^j(x)$ for a positive integer $x$ following the head of $w$ of length $n + j$). -/
lemma sigma_iter (G : P2Map p K M') (w : ℕ → Fin (p ^ K * M')) (hw : InSigma G w) (j : ℕ) :
    InSigma G (shiftSeq^[j] w) := by
  intro n
  obtain ⟨x, hx1, hx⟩ := hw (n + j)
  refine ⟨G.step^[j] x, G.iterate_pos x hx1 j, fun l hl => ?_⟩
  rw [shift_iter_apply, ← hx (l + j) (by omega)]
  show G.cls (G.step^[l] (G.step^[j] x)) = G.cls (G.step^[l + j] x)
  rw [Function.iterate_add_apply]

/-- The left shift is measurable. -/
lemma measurable_shift {n : ℕ} : Measurable (shiftSeq : (ℕ → Fin n) → (ℕ → Fin n)) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (i + 1))

/-- One rotation step (sums in `ℝ≥0∞`): if $g(L) = g(0)$, then $\sum_{j<L}g(j+1) = \sum_{j<L}g(j)$. -/
lemma sum_rot1 (g : ℕ → ℝ≥0∞) (L : ℕ) (h : g L = g 0) :
    ∑ j ∈ Finset.range L, g (j + 1) = ∑ j ∈ Finset.range L, g j := by
  cases L with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ (fun i => g (i + 1)) n, Finset.sum_range_succ' g n, h]

/-- The uniform measure $L^{-1}\sum_{j<L}\delta_{S^jw}$ on the orbit of a periodic point. -/
noncomputable def perMeas {n : ℕ} (w : ℕ → Fin n) (L : ℕ) : Measure (ℕ → Fin n) :=
  (L : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range L, Measure.dirac (shiftSeq^[j] w)

lemma perMeas_apply {n : ℕ} (w : ℕ → Fin n) (L : ℕ) (s : Set (ℕ → Fin n)) :
    perMeas w L s = (L : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range L, s.indicator 1 (shiftSeq^[j] w) := by
  rw [perMeas, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  simp only [Measure.dirac_apply]

end UPOLY1

open scoped ENNReal in
/-- The uniform measure on the orbit of a periodic point is an invariant probability measure on $\Sigma_g$, and its frequencies are those of the word. -/
theorem invOn_periodic {p K M' : ℕ} (G : P2Map p K M') (w : ℕ → Fin (p ^ K * M')) (L : ℕ) (hL : 1 ≤ L)
    (hper : ∀ n, w (n + L) = w n) (hw : InSigma G w) :
    ∃ ν, IsInvOn G ν ∧ freq ν = wordFreq w L := by
  have hL0 : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hLt : (L : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top L
  refine ⟨UPOLY1.perMeas w L, ⟨⟨?_⟩, ⟨UPOLY1.measurable_shift, ?_⟩, ?_⟩, ?_⟩
  · -- Total mass 1
    rw [UPOLY1.perMeas_apply]
    simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hL0 hLt
  · -- Invariance
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply UPOLY1.measurable_shift hs, UPOLY1.perMeas_apply, UPOLY1.perMeas_apply]
    congr 1
    have hg : ∀ j, (shiftSeq ⁻¹' s).indicator (1 : (ℕ → Fin (p ^ K * M')) → ℝ≥0∞) (shiftSeq^[j] w) =
        s.indicator 1 (shiftSeq^[j + 1] w) := by
      intro j
      rw [Function.iterate_succ_apply']
      rfl
    simp only [hg]
    refine UPOLY1.sum_rot1 (fun j => s.indicator 1 (shiftSeq^[j] w)) L ?_
    show s.indicator 1 (shiftSeq^[L] w) = s.indicator 1 (shiftSeq^[0] w)
    rw [UPOLY1.shift_iter_period w L hper]
    rfl
  · -- Zero outside $\Sigma_g$
    rw [UPOLY1.perMeas_apply]
    have h0 : ∀ j ∈ Finset.range L,
        (SigmaSet G)ᶜ.indicator (1 : (ℕ → Fin (p ^ K * M')) → ℝ≥0∞) (shiftSeq^[j] w) = 0 := by
      intro j _
      have hj : shiftSeq^[j] w ∈ SigmaSet G := UPOLY1.sigma_iter G w hw j
      simp [hj]
    rw [Finset.sum_eq_zero h0, mul_zero]
  · -- Frequencies
    funext s
    have hi : ∀ j, ({ω | ω 0 = s} : Set (ℕ → Fin (p ^ K * M'))).indicator
        (1 : (ℕ → Fin (p ^ K * M')) → ℝ≥0∞) (shiftSeq^[j] w) = if w j = s then 1 else 0 := by
      intro j
      by_cases h : w j = s
      · simp [UPOLY1.shift_iter_apply, h]
      · simp [UPOLY1.shift_iter_apply, h]
    simp only [freq, wordFreq]
    rw [UPOLY1.perMeas_apply]
    simp only [hi]
    rw [Finset.sum_boole, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, inv_mul_eq_div]

/-- The set of frequencies is convex. -/
theorem freqSet_convex {p K M' : ℕ} (G : P2Map p K M') : Convex ℝ (FreqSet G) := by
  intro φ1 hφ1 φ2 hφ2 a b ha hb hab
  obtain ⟨ν1, h1, rfl⟩ := hφ1
  obtain ⟨ν2, h2, rfl⟩ := hφ2
  have := h1.1
  have := h2.1
  refine ⟨ENNReal.ofReal a • ν1 + ENNReal.ofReal b • ν2, ⟨⟨?_⟩, ⟨UPOLY1.measurable_shift, ?_⟩, ?_⟩, ?_⟩
  · simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  · rw [Measure.map_add _ _ UPOLY1.measurable_shift, Measure.map_smul, Measure.map_smul, h1.2.1.map_eq,
      h2.2.1.map_eq]
    all_goals exact UPOLY1.measurable_shift.aemeasurable
  · simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, h1.2.2, h2.2.2, mul_zero, add_zero]
  · funext s
    simp only [freq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.add_apply, Measure.smul_apply]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν1 _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν2 _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- $\mathcal U$ is an integer-coefficient linear image of the set of frequencies, so if the latter is a polytope with rational vertices, so is $\mathcal U$. -/
theorem uSet_polytope {p K M' : ℕ} (G : P2Map p K M') (h : RatPolytope (FreqSet G)) : RatPolytope (USet G) := by
  classical
  obtain ⟨F, hFq, hFS⟩ := h
  let Φ : (Fin (p ^ K * M') → ℝ) → (ℕ → ℝ) := fun φ i => ∑ s, φ s * (phiVec G s i : ℝ)
  have hlin : IsLinearMap ℝ Φ := by
    refine ⟨fun x y => ?_, fun c x => ?_⟩
    · funext i
      simp only [Φ, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    · funext i
      simp only [Φ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hU : USet G = Φ '' FreqSet G := by
    ext u
    constructor
    · rintro ⟨ν, hν, rfl⟩
      exact ⟨freq ν, ⟨ν, hν, rfl⟩, rfl⟩
    · rintro ⟨φ, ⟨ν, hν, rfl⟩, rfl⟩
      exact ⟨ν, hν, rfl⟩
  refine ⟨F.image Φ, ?_, ?_⟩
  · intro v hv i
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hv
    choose q hq using hFq φ hφ
    refine ⟨∑ s, q s * (phiVec G s i : ℚ), ?_⟩
    simp only [Φ, hq, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  · rw [hU, hFS, Finset.coe_image, hlin.image_convexHull]

/-- The coordinates of the frequency vector of a word are rational. -/
theorem wordFreq_rat {n : ℕ} (w : ℕ → Fin n) (L : ℕ) (s : Fin n) : ∃ q : ℚ, wordFreq w L s = q :=
  ⟨(((Finset.range L).filter (fun i => w i = s)).card : ℚ) / L, by
    simp only [wordFreq, Rat.cast_div, Rat.cast_natCast]⟩

end Collatz.Buchi.R3.R5E
