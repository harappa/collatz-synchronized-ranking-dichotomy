/-
Implementation of module `U_GAP` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (groups (iii)–(v)).


* `nonnegLoop_gap`: if $g \in \mathcal O$, the slopes of nonnegative loops of length $\le T$ are uniformly less than 1: for some $\eta > 0$,
  $\log\lambda_t(u) \le -\eta$.
* `truncWord_gap`: likewise, the slopes of words of length $\le T$ that are minimal at their end ($\iota_t(z) < 0$, $\iota_l(z) \ge \iota_t(z)$ for $l \le t$,
  $z_t \equiv z \pmod M$) are uniformly less than 1.
* Proof: $\lambda_t(u) = \prod_{i<t}A_{s_i}/d_{s_i}$ depends only on the sequence of classes $(s_i)_{i<t}$ of length $t$, so the values for
  $t \le T$ are finitely many (`UGAP.lamVals_finite`; counted as the image of maps `Fin t → Fin M`, without the language `LangLen`). Each value
  is positive (`lam_pos` of `R5A`) and, by the definition of $\mathcal O$, less than 1: on a nonnegative loop, $\lambda = 1$ would be a neutral
  loop (`NeutralLoop`) and $\lambda > 1$ an expanding loop (`ExpLoop`). For words minimal at their end, $\lambda \ge 1$ would give `ExpTrunc`
  by `UU11.trunc_of_word` of `R5A`. Take $-\eta$ to be the maximum of the negative function $\log$ on a finite set (`UGAP.gap_of_finite`).
* `U_LANG` (`langLen_finite`, `wt_pathWord`) and `U_JM` (`r5J`) are imported but not used
  (the import lines are kept). Upstream there are only proved lemmas of `R5A` (`lam_pos`, `trunc_of_word`) and Mathlib.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_JM

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UGAP

/-- A function that is negative on a finite set is uniformly negative: $f \le -\eta$ for some $\eta > 0$. -/
lemma gap_of_finite {α : Type*} (S : Set α) (hS : S.Finite) (f : α → ℝ) (hf : ∀ a ∈ S, f a < 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ a ∈ S, f a ≤ -η := by
  classical
  rcases hS.toFinset.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun a ha => ?_⟩
    have ha' : a ∈ hS.toFinset := hS.mem_toFinset.2 ha
    rw [h] at ha'
    exact absurd ha' (Finset.notMem_empty a)
  · have hm0 : hS.toFinset.sup' h f < 0 :=
      (Finset.sup'_lt_iff h).2 (fun a ha => hf a (hS.mem_toFinset.1 ha))
    refine ⟨-hS.toFinset.sup' h f, by linarith, fun a ha => ?_⟩
    have hle : f a ≤ hS.toFinset.sup' h f := Finset.le_sup' f (hS.mem_toFinset.2 ha)
    linarith

/-- The slope is determined by the sequence of classes of length $t$. -/
lemma lam_eq_prod_fin {p K M' : ℕ} (G : P2Map p K M') (u t : ℕ) :
    G.lam u t = ∏ i : Fin t, G.slope (G.cls (G.step^[(i : ℕ)] u)) := by
  rw [P2Map.lam, Fin.prod_univ_eq_prod_range (fun l => G.slope (G.cls (G.step^[l] u))) t]

/-- There are finitely many values of slopes of length at most $T$. -/
lemma lamVals_finite {p K M' : ℕ} (G : P2Map p K M') (T : ℕ) :
    {q : ℚ | ∃ u t, t ≤ T ∧ q = G.lam u t}.Finite := by
  have hsub : {q : ℚ | ∃ u t, t ≤ T ∧ q = G.lam u t} ⊆
      ⋃ t ∈ Finset.range (T + 1),
        Set.range (fun c : Fin t → Fin (p ^ K * M') => ∏ i, G.slope (c i)) := by
    rintro q ⟨u, t, ht, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_range, Finset.mem_range]
    exact ⟨t, by omega, fun i => G.cls (G.step^[(i : ℕ)] u), (lam_eq_prod_fin G u t).symm⟩
  exact Set.Finite.subset
    (Set.Finite.biUnion (Finset.finite_toSet _) (fun t _ => Set.finite_range _)) hsub

/-- In $\mathcal O$ the slopes of nonnegative loops are less than 1 (the negation of neutral and expanding loops). -/
lemma lam_lt_one_of_loop {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (u t : ℕ) (hu : 1 ≤ u)
    (hl : G.NonnegLoopAt u t) : G.lam u t < 1 := by
  rcases lt_trichotomy (G.lam u t) 1 with h | h | h
  · exact h
  · exact absurd ⟨u, t, hu, hl, h⟩ hO.2.2.1
  · exact absurd ⟨u, t, hu, hl, h⟩ hO.2.2.2.1

/-- In $\mathcal O$ the slopes of words minimal at their end are less than 1 (the negation of `ExpTrunc`, by `trunc_of_word` of `R5A`). -/
lemma lam_lt_one_of_trunc {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (z t : ℕ) (hz : 1 ≤ z)
    (ht : 1 ≤ t) (hcls : G.cls (G.step^[t] z) = G.cls z) (hneg : G.lev z t < 0)
    (hmin : ∀ l, l ≤ t → G.lev z t ≤ G.lev z l) : G.lam z t < 1 := by
  by_contra hmu
  exact hO.2.2.2.2 (UU11.trunc_of_word G z t hz ht hcls hneg hmin (not_lt.1 hmu))

/-- If the slope lies in $(0, 1)$, then $\log < 0$. -/
lemma log_lam_neg {p K M' : ℕ} (G : P2Map p K M') (u t : ℕ) (h1 : G.lam u t < 1) :
    Real.log ((G.lam u t : ℚ) : ℝ) < 0 := by
  apply Real.log_neg
  · exact_mod_cast G.lam_pos u t
  · exact_mod_cast h1

end UGAP

theorem nonnegLoop_gap {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (T : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ u t, 1 ≤ u → G.NonnegLoopAt u t → t ≤ T → Real.log ((G.lam u t : ℚ) : ℝ) ≤ -η := by
  obtain ⟨η, hη, h⟩ := UGAP.gap_of_finite
    {q : ℚ | ∃ u t, 1 ≤ u ∧ G.NonnegLoopAt u t ∧ t ≤ T ∧ q = G.lam u t}
    ((UGAP.lamVals_finite G T).subset (by
      rintro q ⟨u, t, _, _, ht, rfl⟩
      exact ⟨u, t, ht, rfl⟩))
    (fun q : ℚ => Real.log (q : ℝ))
    (by
      rintro q ⟨u, t, hu, hl, _, rfl⟩
      exact UGAP.log_lam_neg G u t (UGAP.lam_lt_one_of_loop G hO u t hu hl))
  exact ⟨η, hη, fun u t hu hl ht => h _ ⟨u, t, hu, hl, ht, rfl⟩⟩

theorem truncWord_gap {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (T : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ z t, 1 ≤ z → 1 ≤ t → t ≤ T → G.cls (G.step^[t] z) = G.cls z → G.lev z t < 0 →
      (∀ l, l ≤ t → G.lev z t ≤ G.lev z l) → Real.log ((G.lam z t : ℚ) : ℝ) ≤ -η := by
  obtain ⟨η, hη, h⟩ := UGAP.gap_of_finite
    {q : ℚ | ∃ z t, 1 ≤ z ∧ 1 ≤ t ∧ t ≤ T ∧ G.cls (G.step^[t] z) = G.cls z ∧ G.lev z t < 0 ∧
      (∀ l, l ≤ t → G.lev z t ≤ G.lev z l) ∧ q = G.lam z t}
    ((UGAP.lamVals_finite G T).subset (by
      rintro q ⟨z, t, _, _, ht, _, _, _, rfl⟩
      exact ⟨z, t, ht, rfl⟩))
    (fun q : ℚ => Real.log (q : ℝ))
    (by
      rintro q ⟨z, t, hz, ht1, _, hcls, hneg, hmin, rfl⟩
      exact UGAP.log_lam_neg G z t (UGAP.lam_lt_one_of_trunc G hO z t hz ht1 hcls hneg hmin))
  exact ⟨η, hη, fun z t hz ht1 htT hcls hneg hmin => h _ ⟨z, t, hz, ht1, htT, hcls, hneg, hmin, rfl⟩⟩

end Collatz.Buchi.R3.R5N
