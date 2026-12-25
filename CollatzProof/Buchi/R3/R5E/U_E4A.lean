/-
The module `U_E4A` of `R3/R5E`.
The counterpart in the written proof is `e4_1_stmt` (rewritten with the time-reversed one-sided measure $\rho$ instead of the natural extension).
Route: $\{h_m \le k\}$ is an event determined by the first $m$ letters, so it is written with the image measure under the projection $\pi_m$ to the
first $m$ letters, and by `IsRev` the image of $\rho$ under $\pi_m$ is the image of $\nu$ moved by the word reversal $R$ (compared on singletons). Hence
$\nu(h_m \le k) = \rho(h_m \circ \mathrm{rev}_m \le k)$ ($\mathrm{rev}_m$ reverses the first $m$ letters).
Since $h_m(\mathrm{rev}_m\,\omega) \ge \sum_{j<i}\iota(\omega_j)$ ($i \le m$), this is at most
$\rho(B_m)$, $B_m := \{\sum_{j<i}\iota(\omega_j) \le k\ (i \le m)\}$. $B_m$ decreases in $m$, and its intersection is a $\rho$-null set by the hypothesis `h`,
so $\rho(B_m) \to 0$. Of the equality $h_m(\mathrm{rev}_m\,\omega) = \max_{i \le m}\sum_{j<i}\iota(\omega_j)$, only the direction $\ge$ is used.
-/
import CollatzProof.Buchi.R3.R5E.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UE4A

/-- The projection $\pi_m$ to the first $m$ letters. -/
def proj {n : ℕ} (m : ℕ) (ω : ℕ → Fin n) : Fin m → Fin n := fun i => ω i

/-- The reversal $R$ of a word of length $m$. -/
def revW {n : ℕ} (m : ℕ) (u : Fin m → Fin n) : Fin m → Fin n := fun i => u (Fin.rev i)

/-- The reversal $\mathrm{rev}_m$ of the first $m$ letters of a sequence (the rest unchanged). -/
def revS {n : ℕ} (m : ℕ) (ω : ℕ → Fin n) : ℕ → Fin n := fun i => if i < m then ω (m - 1 - i) else ω i

theorem proj_eq_iff {n m : ℕ} {ω ω' : ℕ → Fin n} : proj m ω = proj m ω' ↔ ∀ i < m, ω i = ω' i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i i.isLt

theorem measurable_proj {n : ℕ} (m : ℕ) : Measurable (proj (n := n) m) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurable_revW {n : ℕ} (m : ℕ) : Measurable (revW (n := n) m) := measurable_of_countable _

theorem revW_revW {n m : ℕ} (u : Fin m → Fin n) : revW m (revW m u) = u := by
  funext i
  simp [revW, Fin.rev_rev]

/-- $\pi_m \circ \mathrm{rev}_m = R \circ \pi_m$. -/
theorem proj_revS {n m : ℕ} (ω : ℕ → Fin n) : proj m (revS m ω) = revW m (proj m ω) := by
  funext i
  simp only [proj, revW, revS, if_pos i.isLt, Fin.val_rev]
  congr 1
  omega

/-- An event determined by the first $m$ letters is the pullback of its image under $\pi_m$. -/
theorem preimage_image_of_dep {n : ℕ} (m : ℕ) (Φ : (ℕ → Fin n) → Prop)
    (hΦ : ∀ ω ω', (∀ i < m, ω i = ω' i) → Φ ω → Φ ω') :
    {ω | Φ ω} = proj m ⁻¹' (proj m '' {ω | Φ ω}) := by
  ext ω
  constructor
  · intro h
    exact ⟨ω, h, rfl⟩
  · rintro ⟨ω', hω', he⟩
    exact hΦ ω' ω (proj_eq_iff.1 he) hω'

/-- An event determined by the first $m$ letters is measurable. -/
theorem measurableSet_of_dep {n : ℕ} (m : ℕ) (Φ : (ℕ → Fin n) → Prop)
    (hΦ : ∀ ω ω', (∀ i < m, ω i = ω' i) → Φ ω → Φ ω') : MeasurableSet {ω | Φ ω} := by
  rw [preimage_image_of_dep m Φ hΦ]
  exact measurable_proj m (Set.toFinite _).measurableSet

/-- A restatement of `IsRev`: the image of $\rho$ under $\pi_m$ is the image of $\nu$ moved by the reversal $R$. -/
theorem map_rev {n : ℕ} (ν ρ : Measure (ℕ → Fin n)) (hr : IsRev ν ρ) (ω₀ : ℕ → Fin n) (m : ℕ) :
    Measure.map (proj m) ρ = Measure.map (revW m) (Measure.map (proj m) ν) := by
  rw [Measure.ext_iff_singleton]
  intro u
  rw [Measure.map_apply (measurable_proj m) (measurableSet_singleton u),
    Measure.map_apply (measurable_revW m) (measurableSet_singleton u),
    Measure.map_apply (measurable_proj m) ((Set.toFinite _).measurableSet)]
  set w : ℕ → Fin n := fun i => if h : i < m then u ⟨i, h⟩ else ω₀ i with hw
  have e1 : proj m ⁻¹' {u} = {ω | ∀ i < m, ω i = w i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · intro h i hi
      rw [hw]
      simp only [dif_pos hi]
      rw [← h]
      rfl
    · intro h
      funext i
      show ω i = u i
      rw [h i i.isLt, hw]
      simp only [dif_pos i.isLt]
  have e2 : proj m ⁻¹' (revW m ⁻¹' {u}) = {ω | ∀ i < m, ω i = w (m - 1 - i)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · intro h i hi
      have h1 := congrFun h ⟨m - 1 - i, by omega⟩
      simp only [revW, proj, Fin.val_rev] at h1
      rw [hw]
      simp only [dif_pos (show m - 1 - i < m by omega)]
      rw [← h1]
      congr 1
      omega
    · intro h
      funext j
      show ω ((Fin.rev j : Fin m) : ℕ) = u j
      rw [h _ (Fin.rev j).isLt, hw]
      have hj := j.isLt
      simp only [Fin.val_rev, dif_pos (show m - 1 - (m - (j + 1)) < m by omega)]
      congr 1
      ext
      simp only
      omega
  rw [e1, e2]
  exact hr m w

/-- Transfer by reversal: for an event $\Phi$ determined by the first $m$ letters, $\nu\{\Phi\} = \rho\{\Phi \circ \mathrm{rev}_m\}$. -/
theorem rev_transfer {n : ℕ} (ν ρ : Measure (ℕ → Fin n)) (hr : IsRev ν ρ) (ω₀ : ℕ → Fin n) (m : ℕ)
    (Φ : (ℕ → Fin n) → Prop) (hΦ : ∀ ω ω', (∀ i < m, ω i = ω' i) → Φ ω → Φ ω') :
    ν {ω | Φ ω} = ρ {ω | Φ (revS m ω)} := by
  have hS : MeasurableSet (proj m '' {ω | Φ ω}) := (Set.toFinite _).measurableSet
  have hSr : MeasurableSet (revW m ⁻¹' (proj m '' {ω | Φ ω})) := (Set.toFinite _).measurableSet
  have e2 : {ω | Φ (revS m ω)} = proj m ⁻¹' (revW m ⁻¹' (proj m '' {ω | Φ ω})) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, ← proj_revS]
    constructor
    · intro h
      exact ⟨revS m ω, h, rfl⟩
    · rintro ⟨ω', hω', he⟩
      exact hΦ ω' _ (proj_eq_iff.1 he) hω'
  rw [e2]
  conv_lhs => rw [preimage_image_of_dep m Φ hΦ]
  rw [← Measure.map_apply (μ := ν) (measurable_proj m) hS,
    ← Measure.map_apply (μ := ρ) (measurable_proj m) hSr, map_rev ν ρ hr ω₀ m,
    Measure.map_apply (measurable_revW m) hSr]
  congr 1
  ext u
  simp only [Set.mem_preimage, revW_revW]

end UE4A

namespace UE4A

variable {p K M' : ℕ}

theorem levSeq_congr (G : P2Map p K M') {ω ω' : ℕ → Fin (p ^ K * M')} {l : ℕ}
    (h : ∀ i < l, ω i = ω' i) : levSeq G ω l = levSeq G ω' l := by
  unfold levSeq
  exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]

/-- $h_m$ is determined by the first $m$ letters. -/
theorem htSeq_congr (G : P2Map p K M') {ω ω' : ℕ → Fin (p ^ K * M')} {m : ℕ}
    (h : ∀ i < m, ω i = ω' i) : htSeq G ω m = htSeq G ω' m := by
  unfold htSeq
  rw [levSeq_congr G h,
    Finset.inf'_congr Finset.nonempty_range_add_one rfl (g := levSeq G ω')
      (fun i hi => levSeq_congr G (fun j hj => h j (by rw [Finset.mem_range] at hi; omega)))]

/-- If $h_m(\mathrm{rev}_m\,\omega) \le k$, then $\sum_{j<i}\iota(\omega_j) \le k$ for every $i \le m$. -/
theorem sum_le_of_ht (G : P2Map p K M') (m k : ℕ) (ω : ℕ → Fin (p ^ K * M'))
    (h : htSeq G (revS m ω) m ≤ k) (i : ℕ) (hi : i ≤ m) :
    ∑ j ∈ Finset.range i, G.iota (ω j) ≤ (k : ℤ) := by
  set ω' := revS m ω with hω'
  have hsplit : levSeq G ω' m = levSeq G ω' (m - i) + ∑ j ∈ Finset.range i, G.iota (ω j) := by
    unfold levSeq
    rw [show Finset.range m = Finset.range ((m - i) + i) by congr 1; omega, Finset.sum_range_add]
    congr 1
    have hr := Finset.sum_range_reflect (fun j => G.iota (ω j)) i
    rw [← hr]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    rw [hω']
    simp only [revS, if_pos (show m - i + t < m by omega)]
    congr 2
    omega
  have hinf := Finset.inf'_le (levSeq G ω') (Finset.mem_range.2 (show m - i < m + 1 by omega))
  have hto := Int.self_le_toNat
    (levSeq G ω' m - (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one (levSeq G ω'))
  have hk : ((htSeq G ω' m : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast h
  unfold htSeq at hk
  linarith

end UE4A

open UE4A in
/-- A restatement of `e4_1_stmt`: $\nu(h_m \le k) = \rho(\max_{i \le m}\sum_{j<i}\iota(\omega_j) \le k)$ (the reversed measure), monotone
in $m$. Hence if $\sup_i\sum_{j<i}\iota(\omega_j) = +\infty$ $\rho$-almost everywhere, then `e4_1_stmt` holds. -/
theorem e4_1_reduce {p K M' : ℕ} (G : P2Map p K M') (ν ρ : Measure (ℕ → Fin (p ^ K * M')))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (hr : IsRev ν ρ)
    (h : ∀ᵐ ω ∂ρ, ∀ k : ℕ, ∃ i, (k : ℤ) < ∑ j ∈ Finset.range i, G.iota (ω j)) :
    ∀ k : ℕ, Tendsto (fun m : ℕ => ν {ω | htSeq G ω m ≤ k}) atTop (𝓝 0) := by
  intro k
  obtain ⟨ω₀⟩ : Nonempty (ℕ → Fin (p ^ K * M')) := Measure.nonempty_of_neZero ν
  set B : ℕ → Set (ℕ → Fin (p ^ K * M')) :=
    fun m => {ω | ∀ i ≤ m, ∑ j ∈ Finset.range i, G.iota (ω j) ≤ (k : ℤ)} with hB
  have hBm : ∀ m, MeasurableSet (B m) := fun m =>
    measurableSet_of_dep m (fun ω => ∀ i ≤ m, ∑ j ∈ Finset.range i, G.iota (ω j) ≤ (k : ℤ))
      (fun ω ω' hωω' hΦ i hi => by
        rw [← levSeq, ← levSeq_congr G (fun j hj => hωω' j (by omega))]
        exact hΦ i hi)
  have hBanti : Antitone B := fun m m' hmm' ω hω i hi => hω i (hi.trans hmm')
  have hB0 : ρ (⋂ m, B m) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
    simp only [Set.mem_iInter] at hω
    simp only [Set.mem_setOf_eq, not_forall, not_exists, not_lt]
    refine ⟨k, fun i => ?_⟩
    exact hω i i le_rfl
  have hlim : Tendsto (fun m => ρ (B m)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := ρ) (fun m => (hBm m).nullMeasurableSet) hBanti
      ⟨0, measure_ne_top _ _⟩
    rw [hB0] at this
    exact this
  have hle : ∀ m, ν {ω | htSeq G ω m ≤ k} ≤ ρ (B m) := fun m => by
    rw [rev_transfer ν ρ hr ω₀ m (fun ω => htSeq G ω m ≤ k)
      (fun ω ω' hωω' hΦ => by rw [← htSeq_congr G hωω']; exact hΦ)]
    exact measure_mono fun ω hω i hi => sum_le_of_ht G m k ω hω i hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hle

end Collatz.Buchi.R3.R5E
