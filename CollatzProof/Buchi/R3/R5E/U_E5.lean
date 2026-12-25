/-
The module `U_E5` of `R3/R5E`.


* `ap_weight_zero`: $\nu(A'(\omega_0) > 1) = \nu(A'(\omega_m) > 1)$ (invariance under $S^m$) $\le \nu(h_m \le k) + \nu(\Sigma_g^c)$
  (the first $m+1$ letters of a point $\omega$ of $\Sigma_g$ are the head of the path of a positive integer
  $x$, $h_m(\omega) = h_m(x)$, which is $\le k$ in $\mathcal A_k$), which tends to 0 as $m \to \infty$.
* The assembly cores (namespace `UE5`): `e5_1_of` (part 1 of the corollary from `e4_2_stmt` and `r5L_2b_stmt`), `e5_2_of` (part 2 of the corollary from
  the existence of an ergodic maximizing measure, `e4_1_stmt` and `r5L_2b_stmt`), `e6_of` (the proposition `e6_stmt` from part 2 of the corollary).
* The conditional forms (`*_cond_thm`) use only the upstream statements placed as hypotheses (`r5F_1_stmt`, `r5H_1_stmt`, `r5L_2b_stmt`), and do not go through
  `U_F1B.lean` or `R5N`. `e4_1_thm`, `e4_2_thm`, `*_L_thm` use `r5F1M`, `r5H1M` of `R5N` ($\int f = \log\gamma$ and $\int\iota = 0$ for `e4_1_stmt`) and
  `e4_1_core` of `U_E4B.lean`, `rev_exists` of `U_REV1.lean`, `rev_ergodic` of `U_REV2.lean`, `e4_1_reduce` of `U_E4A.lean`. Only part 2 of the corollary
  and (ii) of `e6_stmt` go through `f1_exists_ergodic` of `U_F1B.lean`. The unconditional forms take `r5L_2b_stmt` from the second half of `r5L_2` of `R5N`.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_E4C
import CollatzProof.Buchi.R3.R5E.U_BIRK
import CollatzProof.Buchi.R3.R5E.U_ABS2
import CollatzProof.Buchi.R3.R5E.U_F1B
import CollatzProof.Buchi.R3.R5E.U_H1B
import CollatzProof.Buchi.R3.R5E.U_E4B
import CollatzProof.Buchi.R3.R5E.U_REV2
import CollatzProof.Buchi.R3.R5N.U_BR4A

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UE5

/-- Coordinates of iterates of the shift. -/
lemma shift_iter_apply {α : Type*} (a : ℕ) (ω : ℕ → α) (j : ℕ) : (shiftSeq^[a] ω) j = ω (a + j) := by
  induction a generalizing ω with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [shiftSeq]
    congr 1
    omega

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

/-- The set where one coordinate has a property is measurable. -/
lemma measurableSet_coord_pred {n : ℕ} (i : ℕ) (P : Fin n → Prop) :
    MeasurableSet {ω : ℕ → Fin n | P (ω i)} :=
  measurable_pi_apply (X := fun _ : ℕ => Fin n) i (Set.toFinite {s | P s}).measurableSet

/-- `dens` in a form independent of the typeclass instance. -/
lemma dens_eq (P : ℕ → Prop) [DecidablePred P] (L : ℕ) :
    dens P L = (((Finset.range L).filter P).card : ℝ) / L := by
  unfold dens
  rw [Finset.filter_congr_decidable]

/-- The proportion of times at which the shift orbit is in a one-letter cylinder is the proportion of the property of that letter. -/
lemma dens_shift_coord {n : ℕ} (ω : ℕ → Fin n) (P : Fin n → Prop) [DecidablePred P] (L : ℕ) :
    dens (fun l => shiftSeq^[l] ω ∈ {ω' : ℕ → Fin n | P (ω' 0)}) L =
      (((Finset.range L).filter (fun l => P (ω l))).card : ℝ) / L := by
  have hfun : (fun l => shiftSeq^[l] ω ∈ {ω' : ℕ → Fin n | P (ω' 0)}) = fun l => P (ω l) := by
    funext l
    show P ((shiftSeq^[l] ω) 0) = P (ω l)
    rw [shift_iter_apply, add_zero]
  rw [hfun, dens_eq]

/-- Assembly of part 1 of the corollary: from `e4_2_stmt` and `r5L_2b_stmt`. -/
lemma e5_1_of (h42 : e4_2_stmt) (hL : r5L_2b_stmt) : e5_1_stmt := by
  intro p K M' G ν hO hν
  have : IsProbabilityMeasure ν := hν.1.1
  obtain ⟨hA, hD⟩ := hL p K M' G ν hO hν
  refine ⟨?_, hA, hD, ?_⟩
  · refine (h42 p K M' G ν hO hν).mono fun ω hω k => ⟨?_, ?_⟩
    · refine squeeze_zero (fun L => by positivity) (fun L => ?_) (hω k)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
      exact_mod_cast Finset.card_le_card fun l hl => by
        rw [Finset.mem_filter] at hl ⊢
        exact ⟨hl.1, hl.2.1⟩
    · refine squeeze_zero (fun L => by positivity) (fun L => ?_) (hω k)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
      exact_mod_cast Finset.card_le_card fun l hl => by
        rw [Finset.mem_filter] at hl ⊢
        exact ⟨hl.1, hl.2.1⟩
  · have hBA := birkhoff_freq ν shiftSeq hν.2.1 {ω | 1 < G.Ap (ω 0)}
      (measurableSet_coord_pred 0 (fun s => 1 < G.Ap s))
    have hBD := birkhoff_freq ν shiftSeq hν.2.1 {ω | 1 < G.dq (ω 0)}
      (measurableSet_coord_pred 0 (fun s => 1 < G.dq s))
    refine (hBA.and hBD).mono fun ω hω => ⟨?_, ?_⟩
    · exact hω.1.congr fun L => dens_shift_coord ω (fun s => 1 < G.Ap s) L
    · exact hω.2.congr fun L => dens_shift_coord ω (fun s => 1 < G.dq s) L

end UE5

open UE5

/-- The core of part 2 of the corollary (a route without Birkhoff): in $\mathcal A_k$, at every point of $\Sigma_g$, the
steps with $A' > 1$ occur at height at most $k$, so $\nu(A' > 1) = \nu(A'(\omega_m) > 1) \le \nu(h_m \le k) \to 0$. -/
theorem ap_weight_zero {p K M' : ℕ} (G : P2Map p K M') (k : ℕ) (hk : InAk G k)
    (ν : Measure (ℕ → Fin (p ^ K * M'))) (hν : IsInvOn G ν)
    (h41 : Tendsto (fun m : ℕ => ν {ω | htSeq G ω m ≤ k}) atTop (𝓝 0)) :
    ν {ω | 1 < G.Ap (ω 0)} = 0 := by
  have hbound : ∀ m : ℕ, ν {ω | 1 < G.Ap (ω 0)} ≤ ν {ω | htSeq G ω m ≤ k} := by
    intro m
    have hpre : ν {ω | 1 < G.Ap (ω 0)} = ν {ω | 1 < G.Ap (ω m)} := by
      have h := (hν.2.1.iterate m).measure_preimage
        (measurableSet_coord_pred (n := p ^ K * M') 0 (fun s => 1 < G.Ap s)).nullMeasurableSet
      rw [← h]
      congr 1
      ext ω
      show 1 < G.Ap ((shiftSeq^[m] ω) 0) ↔ 1 < G.Ap (ω m)
      rw [shift_iter_apply, add_zero]
    rw [hpre]
    calc ν {ω | 1 < G.Ap (ω m)} ≤ ν ({ω | htSeq G ω m ≤ k} ∪ (SigmaSet G)ᶜ) := by
          apply measure_mono
          intro ω hω
          by_cases hs : ω ∈ SigmaSet G
          · left
            obtain ⟨x, hx1, hx⟩ := hs (m + 1)
            have hcong : htSeq G ω m = ht G x m := by
              unfold ht
              exact htSeq_congr G ω (orb G x) m fun i hi => (hx i (by omega)).symm
            have hAp : 1 < G.Ap (orb G x m) := by
              rw [hx m (by omega)]
              exact hω
            show htSeq G ω m ≤ k
            rw [hcong]
            exact hk x hx1 m hAp
          · exact Or.inr hs
      _ ≤ ν {ω | htSeq G ω m ≤ k} + ν (SigmaSet G)ᶜ := measure_union_le _ _
      _ = ν {ω | htSeq G ω m ≤ k} := by rw [hν.2.2, add_zero]
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' h41 hbound)

namespace UE5

/-- Assembly of part 2 of the corollary: from the existence of an ergodic maximizing measure, `e4_1_stmt` and `r5L_2b_stmt`. -/
lemma e5_2_of (hex : ∀ (p K M' : ℕ) (G : P2Map p K M'), ∃ ν, IsErgMax G ν) (h41 : e4_1_stmt)
    (hL : r5L_2b_stmt) : e5_2_stmt := by
  intro p K M' G k hk hO
  obtain ⟨ν, hν⟩ := hex p K M' G
  have h0 := ap_weight_zero G k hk ν hν.1 (h41 p K M' G ν hO hν k)
  have hpos := (hL p K M' G ν hO hν).1
  rw [h0] at hpos
  exact lt_irrefl _ hpos

/-- Assembly of `e6_stmt`: (i), (iii) are `e6_unc_thm`, (ii) is `inAk_of_cstar` and part 2 of the corollary, and halting is `halts_iff_thm`. -/
lemma e6_of (h52 : e5_2_stmt) : e6_stmt := by
  intro p K M' G k
  obtain ⟨h1, h3⟩ := e6_unc_thm p K M' G k
  refine ⟨h1, fun h => ?_, h3⟩
  have hA := inAk_of_cstar G k h
  have hnO := h52 p K M' G k hA
  exact ⟨hA, hnO, (halts_iff_thm p K M' G).2 hnO⟩

/-- `r5L_2b_stmt` (the second half of `r5L_2` of `R5N`). -/
lemma r5L_2b_holds : r5L_2b_stmt := fun p K M' G ν hO hν =>
  ⟨(R5N.r5L_2 p K M' G ν hO hν).2.2.1, (R5N.r5L_2 p K M' G ν hO hν).2.2.2⟩

end UE5

theorem e5_1_cond_thm : e5_1_cond_stmt := fun hF hH hL => e5_1_of (e4_2_cond_thm hF hH) hL

theorem e5_2_cond_thm : e5_2_cond_stmt := fun hF hH hL =>
  e5_2_of (fun p K M' G => (hF p K M' G).2.1) (e4_1_cond_thm hF hH) hL

theorem e6_cond_thm : e6_cond_stmt := fun hF hH hL => e6_of (e5_2_cond_thm hF hH hL)

/-- `e4_1_stmt` (unconditional). -/
theorem e4_1_thm : e4_1_stmt := by
  intro p K M' G ν hO hν
  have : IsProbabilityMeasure ν := hν.1.1
  obtain ⟨ρ, hρP, hρS, hr⟩ := rev_exists ν hν.1.2.1
  have hρE := rev_ergodic ν ρ hν.2.1 hρS hr
  have hf : ∫ ω, fval G ω ∂ν = Real.log G.gam := (R5N.r5F1M p K M' G).2 ν hν
  have hι : ∫ ω, (G.iota (ω 0) : ℝ) ∂ν = 0 := R5N.r5H1M p K M' G ν hO hν
  exact e4_1_reduce G ν ρ hr (e4_1_core G ν ρ hO hν hf hι hρE hr)

/-- `e4_2_stmt` (unconditional). -/
theorem e4_2_thm : e4_2_stmt := fun p K M' G ν hO hν => e4_2_core G ν hν (e4_1_thm p K M' G ν hO hν)

/-- Conditional: part 1 of the corollary (with only the second half `r5L_2b_stmt` as a hypothesis). -/
theorem e5_1_L_thm : r5L_2b_stmt → e5_1_stmt := fun hL => e5_1_of e4_2_thm hL

/-- Conditional: part 2 of the corollary (likewise). -/
theorem e5_2_L_thm : r5L_2b_stmt → e5_2_stmt := fun hL =>
  e5_2_of (fun _ _ _ G => f1_exists_ergodic G) e4_1_thm hL

/-- Conditional: `e6_stmt` (likewise). -/
theorem e6_L_thm : r5L_2b_stmt → e6_stmt := fun hL => e6_of (e5_2_L_thm hL)

/-- Part 1 of the corollary (unconditional: `r5L_2b_stmt` comes from `R5N.r5L_2`). -/
theorem e5_1_thm : e5_1_stmt := e5_1_L_thm r5L_2b_holds

/-- Part 2 of the corollary (unconditional: the existence of a maximizing measure is `f1_exists_ergodic`). -/
theorem e5_2_thm : e5_2_stmt := e5_2_L_thm r5L_2b_holds

/-- `e6_stmt` (unconditional). -/
theorem e6_thm : e6_stmt := e6_L_thm r5L_2b_holds

end Collatz.Buchi.R3.R5E
