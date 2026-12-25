/-
The method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`): implementation of the module `U_RBBar`.
The upstream module `U_RunCount` is imported
through `U_RunCount`. Auxiliary lemmas would go in the namespace `Collatz.Buchi.R3.F28b.URBBar` (there are none).
Written proof: the proof of theorem `F28b.rbBar` ($B$ is fixed before the induction, and the counting step of the proof of `TransCh.transCh` is replaced by `F28b.runCount`).

-/
import CollatzProof.Buchi.R3.F28b.U_RunCount
import CollatzProof.Buchi.R3.TransCh.U_Core
import CollatzProof.Buchi.R3.TransCh.U_Count
import CollatzProof.Buchi.R3.TransCh.U_ChainB

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

open Collatz.Buchi

universe u v

/-- If $f(t)/t \to 0$, there is $B$ with $f(B+1) < B + 1$ (a general form of the base lemma `exists_B_of_tendsto`). -/
theorem exists_B_lin {f : ℕ → ℝ}
    (h : Filter.Tendsto (fun t : ℕ => f t / (t : ℝ)) Filter.atTop (nhds 0)) :
    ∃ B : ℕ, f (B + 1) < (B : ℝ) + 1 := by
  -- Put $\Phi := f/2$ into the base lemma: $2\Phi(B+1) + 1 < B + 1$ gives $f(B+1) < B + 1$
  have h2 : Filter.Tendsto (fun t : ℕ => (f t / 2) / (t : ℝ)) Filter.atTop (nhds 0) := by
    have := h.div_const 2
    rw [zero_div] at this
    refine this.congr (fun t => ?_)
    ring
  obtain ⟨B, hB⟩ := TransCh.exists_B_of_tendsto h2
  exact ⟨B, by linarith⟩

/-- The right side of `F28b.runCount` divided by $t$ tends to 0 ($\Phi(t)/t \to 0$, $\psi(t)/t \to 0$, $u, w$ constants). Used in the last step of the proofs of
`F28b.rbBar` and corollary `F28b.noAbsorb`. -/
theorem tendsto_runBound {Φ ψ : ℕ → ℝ} (u w : ℝ)
    (hΦ : Filter.Tendsto (fun t : ℕ => Φ t / (t : ℝ)) Filter.atTop (nhds 0))
    (hψ : Filter.Tendsto (fun t : ℕ => ψ t / (t : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t : ℕ => (Φ t + u + w * (Φ t + ψ t + 1)) / (t : ℝ)) Filter.atTop (nhds 0) := by
  have hc : ∀ c : ℝ, Filter.Tendsto (fun t : ℕ => c / (t : ℝ)) Filter.atTop (nhds 0) :=
    fun c => tendsto_const_div_atTop_nhds_zero_nat c
  have h := (hΦ.add (hc u)).add (((hΦ.add hψ).add (hc 1)).const_mul w)
  simp only [add_zero, mul_zero] at h
  refine h.congr (fun t => ?_)
  ring

/-- **Theorem `F28b.rbBar`**. From the base lemmas `transCh_core`, `isChain_rel`, `isChain_FD` and `runCount`. -/
theorem rbBar : rbBar_stmt := by
  intro R hB D hD ιG ιH ιF iG iH iF G E K hG H φ hH F r k0 hF ψ hψ X0 hcov
  obtain ⟨htrans, hwf, hdesc⟩ := hB
  obtain ⟨_, hlimΦ, _⟩ := TransCh.chainSparse_sum H φ hH
  obtain ⟨hlimψ, hτ⟩ := hψ
  obtain ⟨B, hBlt⟩ := exists_B_lin (tendsto_runBound (rStar k0 : ℝ) (rStar r : ℝ) hlimΦ hlimψ)
  apply TransCh.transCh_core ⟨htrans, hwf, hdesc⟩ hD G E K hG X0 B
  intro x hx y hy
  by_contra hno
  push Not at hno
  have hcov' : ∀ k, 1 ≤ k → k ≤ B + 1 → (∃ i, H i (y k) x) ∨ (∃ j, F j (y k) x) := by
    intro k hk1 hk2
    have hR := TransCh.isChain_rel htrans hdesc (by omega) hy k hk1 hk2
    have hFD := TransCh.isChain_FD hy k hk1 hk2
    rcases hcov (y k) x hR hFD with h | h | h | h
    · obtain ⟨l, hl⟩ := h
      exact absurd hl (hno k hk1 hk2 l)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hx
  have h1 := runCount D H φ hH F r k0 hF x (B + 1) y hy hcov'
  have h2 := hτ x (B + 1) y (by omega) hy
  have h3 : (0 : ℝ) ≤ rStar r := by positivity
  push_cast at h1 hBlt
  nlinarith

theorem rbBarOne : rbBarOne_stmt := by
  intro R hB D hD ιG ιH iG iH G E K hG H φ hH F r k0 hF X0 hcov
  refine @rbBar R hB D hD ιG ιH Unit iG iH inferInstance G E K hG H φ hH (fun _ => F) (fun _ => r)
    (fun _ => k0) (fun _ => hF) (fun _ => 0) ⟨?_, ?_⟩ X0 ?_
  · simp
  · intro x t y _ _
    rw [transCount_subsingleton]
    simp
  · intro y x hR hFD
    rcases hcov y x hR hFD with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨(), h⟩))
    · exact Or.inr (Or.inr (Or.inr h))

end Collatz.Buchi.R3.F28b
