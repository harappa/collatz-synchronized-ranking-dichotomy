/-
The method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`): implementation of the module `U_AltChain`.
Proves `altChain`, `altChainR`, `transNot13`.
Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.F28b.UAltChain`.
Written proof: theorem `F28b.altChain` is the case $\lambda_k \in \{1, 3\}$ of corollary `F28b.altChainL`
(the remark after the corollary), and $\tau_t = t - 1$ (sparse transitions for $\{1, 3\}$ fail).

-/
import CollatzProof.Buchi.R3.F28b.U_AltChainL
import CollatzProof.Buchi.R3.F28b.U_Basic
import CollatzProof.Buchi.R3.TransCh.U_ChainA

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

open Collatz.Buchi

universe u v

/-- **Theorem `F28b.altChain`**. From corollary `F28b.altChainL` and the edge lemmas (the remark in the written proof: "theorem `F28b.altChain` is the case
$\lambda_k \in \{1, 3\}$ of corollary `F28b.altChainL`"). -/
theorem altChain : altChain_stmt := by
  intro D hD b hb t ht a ha N
  obtain ⟨hc2, hc2h, hc1, -, -⟩ := c_bounds
  apply altChainL D hD b hb t ht a
  · intro k _ _
    rcases ha with ⟨_, ha⟩ | ⟨_, ha⟩
    · rw [ha k]
      split_ifs <;> norm_num
    · rw [ha k]
  · intro k _ _
    rcases ha with ⟨hα, ha⟩ | ⟨hα, ha⟩
    · rw [ha k, ha (k + 1)]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        exact winEdge_three_one (by omega) hα.le
      · rw [ite_eq_left h, ite_eq_right (by omega)]
        exact winEdge_one_three (by omega) (le_trans hα.le (by linarith))
    · rw [ha k, ha (k + 1)]
      exact winEdge_one_one (by omega) (hα.imp_left le_of_lt)

theorem altChainR : altChainR_stmt := by
  intro D hD b hb t ht a ha N
  obtain ⟨x, hx, y, hy, hclose⟩ := altChain D hD b hb t ht a ha N
  refine ⟨x, hx, y, hy, fun k h1 h2 => ?_⟩
  obtain ⟨m, hm⟩ := hclose k h1 h2
  have hR : Rab (a k) b (y k) x := by
    refine ⟨m, le_trans hm ?_⟩
    have : (0 : ℝ) ≤ (x : ℝ) + 1 := by positivity
    nlinarith
  refine ⟨hR, ?_⟩
  have hak : a k = 1 ∨ a k = 3 := by
    rcases ha with ⟨_, ha⟩ | ⟨_, ha⟩
    · rw [ha k]
      split_ifs <;> simp
    · exact Or.inl (ha k)
  rcases hak with h | h
  · exact Or.inl (h ▸ hR)
  · exact Or.inr (h ▸ hR)

namespace UAltChain

/-- For the chain with the alternating class sequence $a_k := 1$ ($k$ odd), $3$ ($k$ even), the number of transitions is $t - 1$ ($\tau_t(x) = t - 1$ in the written proof).
From case (I) of theorem `F28b.altChain`. -/
theorem trans_count_full {D : ℕ} (hD : 8 ≤ D) (hα : Int.fract (Real.logb 2 (D : ℝ)) < c2)
    {b : ℝ} (hb : 0 < b) (t : ℕ) (ht : 1 ≤ t) :
    ∃ x, ∃ y : ℕ → ℕ, TransCh.IsChain D x t y ∧
      transCount ![Rab 1 b, Rab 3 b] x t y = t - 1 := by
  obtain ⟨x, -, y, hy, hR⟩ := altChainR D hD b hb t ht (fun k => if k % 2 = 1 then 1 else 3)
    (Or.inl ⟨hα, fun _ => rfl⟩) 0
  refine ⟨x, y, hy, ?_⟩
  unfold transCount
  -- `transCount` is defined under `open Classical in`, so the `Decidable` instance is matched by giving `Classical.propDecidable` explicitly
  rw [@Finset.filter_true_of_mem _ _ (fun _ => Classical.propDecidable _) _ ?_, Nat.card_Icc]
  · omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 := (hR k hk.1 (by omega)).1
    have h2 := (hR (k + 1) (by omega) (by omega)).1
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · -- $k$ even: $y_k$ is in class 3 (index 1), $y_{k+1}$ in class 1 (index 0)
      have e1 : (if k % 2 = 1 then 1 else 3) = 3 := ite_eq_right (by omega)
      have e2 : (if (k + 1) % 2 = 1 then 1 else 3) = 1 := ite_eq_left (by omega)
      simp only [e1] at h1
      simp only [e2] at h2
      exact ⟨1, 0, by decide, by simpa using h1, by simpa using h2⟩
    · -- $k$ odd: $y_k$ is in class 1 (index 0), $y_{k+1}$ in class 3 (index 1)
      have e1 : (if k % 2 = 1 then 1 else 3) = 1 := ite_eq_left h
      have e2 : (if (k + 1) % 2 = 1 then 1 else 3) = 3 := ite_eq_right (by omega)
      simp only [e1] at h1
      simp only [e2] at h2
      exact ⟨0, 1, by decide, by simpa using h1, by simpa using h2⟩

end UAltChain

/-- "Sparse transitions for $\{1, 3\}$ fail". -/
theorem transNot13 : transNot13_stmt := by
  intro D hD hα b hb
  refine ⟨fun t ht => UAltChain.trans_count_full hD hα hb t ht, ?_⟩
  rintro ψ ⟨hlim, hbound⟩
  -- $\psi(t) \ge t - 1$ for $t \ge 1$
  have hge : ∀ t : ℕ, 1 ≤ t → (t : ℝ) - 1 ≤ ψ t := by
    intro t ht
    obtain ⟨x, y, hy, hc⟩ := UAltChain.trans_count_full hD hα hb t ht
    have hb' := hbound x t y ht hy
    rw [hc] at hb'
    have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub ht, Nat.cast_one]
    linarith
  -- If $\psi(t)/t \to 0$, then eventually $\psi(t)/t < 1/4$; for $t \ge 2$, $\psi(t)/t \ge 1/2$, a contradiction
  obtain ⟨t, hlt, ht2⟩ :=
    ((hlim.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and
      (Filter.eventually_ge_atTop 2)).exists
  have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have htpos : (0 : ℝ) < t := by linarith
  have h1 := hge t (by omega)
  rw [div_lt_iff₀ htpos] at hlt
  linarith

end Collatz.Buchi.R3.F28b
