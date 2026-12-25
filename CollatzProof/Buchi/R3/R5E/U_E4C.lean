/-
The module `U_E4C` of `R3/R5E`.


* `ht_window`: shrinking the window to $[l - m, l]$ makes the minimum larger (the inequality in the written proof of `e4_2_stmt`).
  The level of $\omega' := S^{l-m}\omega$ is $\iota_i(\omega') = \iota_{l-m+i}(\omega) - \iota_{l-m}(\omega)$.
* `e4_2_core`: apply `birkhoff_freq` to $B_{m,k} := \{h_m \le k\}$ (measurable, since it is determined by the coordinates $0, \ldots, m-1$);
  from $\#\{l < L \mid h_l(\omega) \le k\} \le m + \#\{l' < L \mid S^{l'}\omega \in B_{m,k}\}$ (`ht_window`), the upper density is
  at most $\nu(B_{m,k})$. By hypothesis $\nu(B_{m,k}) \to 0$ as $m \to \infty$. Remove the null sets for countably many $(m, k)$ (`ae_all_iff`).
* `e4_2_cond_thm`: `e4_1_cond_thm` (`U_E4B.lean`) and `e4_2_core`.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_E4B
import CollatzProof.Buchi.R3.R5E.U_BIRK

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UE4C

/-- Coordinates of iterates of the shift. -/
lemma shift_iter_apply {α : Type*} (a : ℕ) (ω : ℕ → α) (j : ℕ) : (shiftSeq^[a] ω) j = ω (a + j) := by
  induction a generalizing ω with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [shiftSeq]
    congr 1
    omega

/-- The level of the shifted sequence. -/
lemma levSeq_shift {p K M' : ℕ} (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) (a i : ℕ) :
    levSeq G (shiftSeq^[a] ω) i = levSeq G ω (a + i) - levSeq G ω a := by
  unfold levSeq
  rw [Finset.sum_range_add]
  simp only [shift_iter_apply]
  ring

/-- The height is determined by the coordinates $0, \ldots, m-1$ alone. -/
lemma htSeq_congr {p K M' : ℕ} (G : P2Map p K M') (ω ω' : ℕ → Fin (p ^ K * M')) (m : ℕ)
    (h : ∀ i < m, ω i = ω' i) : htSeq G ω m = htSeq G ω' m := by
  have hlev : ∀ j ≤ m, levSeq G ω j = levSeq G ω' j := by
    intro j hj
    unfold levSeq
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h i (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)]
  unfold htSeq
  rw [hlev m le_rfl]
  congr 2
  exact Finset.inf'_congr _ rfl fun j hj => hlev j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

/-- The projection to the head (length $m$). -/
def proj {n : ℕ} (m : ℕ) (ω : ℕ → Fin n) : Fin m → Fin n := fun i => ω i

lemma measurable_proj {n : ℕ} (m : ℕ) : Measurable (proj (n := n) m) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)

/-- A set determined by the coordinates $0, \ldots, m-1$ alone is measurable. -/
lemma measurableSet_of_head {n : ℕ} (m : ℕ) (S : Set (ℕ → Fin n))
    (hS : ∀ ω ω', (∀ i < m, ω i = ω' i) → ω ∈ S → ω' ∈ S) : MeasurableSet S := by
  have hEq : S = proj m ⁻¹' (proj m '' S) := by
    ext ω
    constructor
    · intro hω
      exact ⟨ω, hω, rfl⟩
    · rintro ⟨ω', hω', he⟩
      refine hS ω' ω (fun i hi => ?_) hω'
      have := congrFun he ⟨i, hi⟩
      simpa [proj] using this
  rw [hEq]
  exact measurable_proj m (Set.toFinite _).measurableSet

/-- The set $B_{m,k}$ of low heights is measurable. -/
lemma measurableSet_htLe {p K M' : ℕ} (G : P2Map p K M') (m k : ℕ) :
    MeasurableSet {ω : ℕ → Fin (p ^ K * M') | htSeq G ω m ≤ k} :=
  measurableSet_of_head m _ fun ω ω' h hω => by
    change htSeq G ω m ≤ k at hω
    change htSeq G ω' m ≤ k
    rwa [← htSeq_congr G ω ω' m h]

/-- Counting: if $P(l)$ and $l \ge m$ imply $Q(l - m)$, then $\#\{l < L \mid P\} \le m + \#\{l < L \mid Q\}$. -/
lemma card_filter_le_shift (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (m L : ℕ)
    (h : ∀ l, m ≤ l → P l → Q (l - m)) :
    ((Finset.range L).filter P).card ≤ m + ((Finset.range L).filter Q).card := by
  have hsub : (Finset.range L).filter P ⊆
      Finset.range m ∪ ((Finset.range L).filter Q).image (fun l' => l' + m) := by
    intro l hl
    rw [Finset.mem_filter, Finset.mem_range] at hl
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    by_cases hlm : l < m
    · exact Or.inl hlm
    · right
      refine ⟨l - m, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, h l (by omega) hl.2⟩
  calc ((Finset.range L).filter P).card
      ≤ (Finset.range m ∪ ((Finset.range L).filter Q).image (fun l' => l' + m)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range m).card + (((Finset.range L).filter Q).image (fun l' => l' + m)).card :=
        Finset.card_union_le _ _
    _ ≤ m + ((Finset.range L).filter Q).card := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left Finset.card_image_le _

/-- `dens` in a form independent of the typeclass instance. -/
lemma dens_eq (P : ℕ → Prop) [DecidablePred P] (L : ℕ) :
    dens P L = (((Finset.range L).filter P).card : ℝ) / L := by
  unfold dens
  rw [Finset.filter_congr_decidable]

/-- A nonnegative sequence that is eventually at most $\varepsilon$ for every $\varepsilon > 0$ converges to 0. -/
lemma tendsto_zero_of_eventually_le (a : ℕ → ℝ) (h0 : ∀ L, 0 ≤ a L)
    (h : ∀ ε > 0, ∀ᶠ L in atTop, a L ≤ ε) : Tendsto a atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun L => lt_of_lt_of_le hb (h0 L), fun b hb => ?_⟩
  exact (h (b / 2) (by linarith)).mono fun L hL => by linarith

end UE4C

open UE4C

/-- The window inequality of `e4_2_stmt`: for $l \ge m$, $h_l(\omega) \ge h_m(S^{l-m}\omega)$. -/
theorem ht_window {p K M' : ℕ} (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) (m l : ℕ) (hml : m ≤ l) :
    htSeq G (shiftSeq^[l - m] ω) m ≤ htSeq G ω l := by
  set a := l - m with ha
  have hal : a + m = l := by omega
  unfold htSeq
  apply Int.toNat_le_toNat
  -- The overall minimum minus $\iota_a$ is at most the minimum over the window of the shifted sequence
  have hinf : (Finset.range (l + 1)).inf' Finset.nonempty_range_add_one (levSeq G ω) - levSeq G ω a ≤
      (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one (levSeq G (shiftSeq^[a] ω)) := by
    refine Finset.le_inf' _ _ fun i hi => ?_
    rw [levSeq_shift]
    have hi' : a + i ∈ Finset.range (l + 1) := by
      rw [Finset.mem_range] at hi ⊢
      omega
    have := Finset.inf'_le (levSeq G ω) hi'
    linarith
  rw [levSeq_shift, hal]
  linarith

/-- The core of `e4_2_stmt` (with the conclusion of `e4_1_stmt` as a hypothesis; used by `U_E5.lean` without going through the existence item of `r5F_1_stmt`):
if $\nu$ is ergodic and $\nu(h_m \le k) \to 0$ for every $k$, then for almost every $\omega$ the density of the times of height $\le k$ is 0. -/
theorem e4_2_core {p K M' : ℕ} (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))) (hν : IsErgMax G ν)
    (h41 : ∀ k : ℕ, Tendsto (fun m : ℕ => ν {ω | htSeq G ω m ≤ k}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂ν, ∀ k : ℕ,
      Tendsto (fun L : ℕ => (((Finset.range L).filter (fun l => htSeq G ω l ≤ k)).card : ℝ) / L) atTop (𝓝 0) := by
  have : IsProbabilityMeasure ν := hν.1.1
  -- Birkhoff for the countably many $B_{m,k}$
  have hB : ∀ᵐ ω ∂ν, ∀ k m : ℕ, Tendsto
      (fun L => dens (fun l => shiftSeq^[l] ω ∈ {ω' : ℕ → Fin (p ^ K * M') | htSeq G ω' m ≤ k}) L) atTop
      (𝓝 (ν {ω' : ℕ → Fin (p ^ K * M') | htSeq G ω' m ≤ k}).toReal) := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro m
    exact birkhoff_freq ν shiftSeq hν.2.1 _ (measurableSet_htLe G m k)
  filter_upwards [hB] with ω hω k
  refine tendsto_zero_of_eventually_le _ (fun L => by positivity) fun ε hε => ?_
  -- Take $m$ with $\nu(B_{m,k}) < \varepsilon/3$
  have hk : Tendsto (fun m : ℕ => (ν {ω' | htSeq G ω' m ≤ k}).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h41 k)
    rw [ENNReal.toReal_zero] at this
    exact this
  obtain ⟨m, hm⟩ := (hk.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))).exists
  -- The Birkhoff convergence for that $m$, and $m / L \to 0$
  have h1 : ∀ᶠ L in atTop, dens (fun l => htSeq G (shiftSeq^[l] ω) m ≤ k) L <
      (ν {ω' : ℕ → Fin (p ^ K * M') | htSeq G ω' m ≤ k}).toReal + ε / 3 :=
    (hω k m).eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ L : ℕ in atTop, (m : ℝ) / L < ε / 3 := by
    have : Tendsto (fun L : ℕ => (m : ℝ) / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact this.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, h2] with L hL1 hL2
  -- The counting inequality
  have hcount := card_filter_le_shift (fun l => htSeq G ω l ≤ k)
    (fun l => htSeq G (shiftSeq^[l] ω) m ≤ k) m L
    (fun l hl hP => le_trans (ht_window G ω m l hl) hP)
  have hdens : dens (fun l => htSeq G (shiftSeq^[l] ω) m ≤ k) L =
      (((Finset.range L).filter (fun l => htSeq G (shiftSeq^[l] ω) m ≤ k)).card : ℝ) / L :=
    dens_eq _ L
  have hle : (((Finset.range L).filter (fun l => htSeq G ω l ≤ k)).card : ℝ) / L ≤
      (m : ℝ) / L + dens (fun l => htSeq G (shiftSeq^[l] ω) m ≤ k) L := by
    rw [hdens, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
    exact_mod_cast hcount
  linarith

theorem e4_2_cond_thm : e4_2_cond_stmt := by
  intro hF hH p K M' G ν hO hν
  exact e4_2_core G ν hν (e4_1_cond_thm hF hH p K M' G ν hO hν)

end Collatz.Buchi.R3.R5E
