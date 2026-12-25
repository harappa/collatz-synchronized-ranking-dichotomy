/-
Implementation of module `U_TCM` of `R3/F28a`.

Source: the proof of theorem `F28a.transChM_stmt` in the written proof
($B$ with $B + 1 > 2\Phi(B+1) + \psi(B+1) + 1$, $N$ the indices in chain-sparse cells, $M := [1, B+1] \setminus N$,
a transition if $k, k+1 \in M$, and $\#M \le \#N + \psi(B+1) + 1$).
Lemmas of the base used: `transCh_core` (U_Core), `exists_B_of_tendsto` and `chainSparse_sum` (U_Count),
`isChain_rel` (U_ChainB), `isChain_FD` (U_ChainA).
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.TransCh.U_Core
import CollatzProof.Buchi.R3.TransCh.U_Count
import CollatzProof.Buchi.R3.TransCh.U_ChainB

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

/-- Counting runs: the number of elements of $S \subseteq [1, t]$ is at most the size of the complement plus the number of elements whose successor is also in $S$, plus 1. -/
theorem runs_card_le (t : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 t) :
    S.card ≤ (Finset.Icc 1 t \ S).card + (S.filter (fun k => k + 1 ∈ S)).card + 1 := by
  -- an element of $S$ is one of: "the successor is also in $S$", "$k = t$", "the successor is in the complement (preimage under $k \mapsto k + 1$)"
  have hsub : S ⊆ (S.filter (fun k => k + 1 ∈ S)) ∪ ({t} ∪ (Finset.Icc 1 t \ S).image (fun k => k - 1)) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp (hS hk)
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    by_cases h1 : k + 1 ∈ S
    · exact Or.inl (Finset.mem_filter.mpr ⟨hk, h1⟩)
    · by_cases h2 : k = t
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ⟨k + 1, ?_, by omega⟩)
        rw [Finset.mem_sdiff, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, h1⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (S.filter (fun k => k + 1 ∈ S))
    ({t} ∪ (Finset.Icc 1 t \ S).image (fun k => k - 1))
  have h3 := Finset.card_union_le ({t} : Finset ℕ) ((Finset.Icc 1 t \ S).image (fun k => k - 1))
  have h4 : ((Finset.Icc 1 t \ S).image (fun k => k - 1)).card ≤ (Finset.Icc 1 t \ S).card :=
    Finset.card_image_le
  rw [Finset.card_singleton] at h3
  omega

/-- A version of `exists_B_of_tendsto` of the base with two rates: there is $B$ with $B + 1 > 2\Phi(B+1) + \psi(B+1) + 1$. -/
theorem exists_B_of_tendsto2 {Φ ψ : ℕ → ℝ}
    (hΦ : Filter.Tendsto (fun t : ℕ => Φ t / (t : ℝ)) Filter.atTop (nhds 0))
    (hψ : Filter.Tendsto (fun t : ℕ => ψ t / (t : ℝ)) Filter.atTop (nhds 0)) :
    ∃ B : ℕ, 2 * Φ (B + 1) + ψ (B + 1) + 1 < ((B + 1 : ℕ) : ℝ) := by
  -- apply the lemma of the base to $\Phi' := \Phi + \psi/2$
  have hlim : Filter.Tendsto (fun t : ℕ => (Φ t + ψ t / 2) / (t : ℝ)) Filter.atTop (nhds 0) := by
    have h := hΦ.add (hψ.const_mul (1 / 2 : ℝ))
    rw [mul_zero, add_zero] at h
    refine h.congr (fun t => ?_)
    ring
  obtain ⟨B, hB⟩ := exists_B_of_tendsto hlim
  refine ⟨B, ?_⟩
  push_cast
  linarith

theorem transChM_thm : transChM_stmt := by
  intro R hB D hD ιG ιH ιF iG iH iF G E K hG H φ hH S hS F hFS ψ hψ hτ X0 hcov
  obtain ⟨htrans, hwf, hdesc⟩ := hB
  obtain ⟨_, hlim, hcnt⟩ := chainSparse_sum H φ hH
  obtain ⟨B, hBlt⟩ := exists_B_of_tendsto2 hlim hψ
  apply transCh_core ⟨htrans, hwf, hdesc⟩ hD G E K hG X0 B
  intro x hx y hy
  by_contra hno
  push Not at hno
  classical
  -- $N$: the indices in chain-sparse cells. $M$: its complement
  let N : Finset ℕ := (Finset.Icc 1 (B + 1)).filter (fun k => ∃ i, H i (y k) x)
  have hNsub : N ⊆ Finset.Icc 1 (B + 1) := Finset.filter_subset _ _
  have hNH : ∀ k ∈ N, (fun y x => ∃ i, H i y x) (y k) x := fun k hk => (Finset.mem_filter.mp hk).2
  have hcardN : (N.card : ℝ) ≤ ∑ i, φ i (B + 1) := hcnt x (B + 1) y (by omega) hy N hNsub hNH
  let M : Finset ℕ := Finset.Icc 1 (B + 1) \ N
  have hMsub : M ⊆ Finset.Icc 1 (B + 1) := Finset.sdiff_subset
  -- the points with indices in $M$ lie in one of the $F$
  have hMF : ∀ k ∈ M, ∃ i, F i (y k) x := by
    intro k hk
    have hk' := Finset.mem_sdiff.mp hk
    have hk1 := Finset.mem_Icc.mp hk'.1
    have hR := isChain_rel htrans hdesc (by omega) hy k hk1.1 hk1.2
    have hF := isChain_FD hy k hk1.1 hk1.2
    rcases hcov (y k) x hR hF with h | h | h | h
    · obtain ⟨l, hl⟩ := h
      exact absurd hl (hno k hk1.1 hk1.2 l)
    · exact absurd (Finset.mem_filter.mpr ⟨hk'.1, h⟩) hk'.2
    · exact h
    · exact absurd h hx
  -- if $k, k + 1 \in M$, there is a transition (the same $F_i$ would contradict self-avoidance)
  let P : Finset ℕ := M.filter (fun k => k + 1 ∈ M)
  have hPsub : P ⊆ Finset.Icc 1 (B + 1 - 1) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have h1 := Finset.mem_Icc.mp (hMsub hk'.1)
    have h2 := Finset.mem_Icc.mp (hMsub hk'.2)
    rw [Finset.mem_Icc]
    omega
  have hPtr : ∀ k ∈ P, ∃ i j, i ≠ j ∧ F i (y k) x ∧ F j (y (k + 1)) x := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    obtain ⟨i, hi⟩ := hMF k hk'.1
    obtain ⟨j, hj⟩ := hMF (k + 1) hk'.2
    refine ⟨i, j, ?_, hi, hj⟩
    rintro rfl
    have h2 := Finset.mem_Icc.mp (hMsub hk'.2)
    exact hS i (y k) (y (k + 1)) (hFS i _ _ hi) (hy.2 k (by omega)) (hFS i _ _ hj)
  have hcardP : (P.card : ℝ) ≤ ψ (B + 1) := hτ x (B + 1) y (by omega) hy P hPsub hPtr
  -- counting
  have hcompl : Finset.Icc 1 (B + 1) \ M = N := Finset.sdiff_sdiff_eq_self hNsub
  have hruns : M.card ≤ N.card + P.card + 1 := by
    have h := runs_card_le (B + 1) M hMsub
    rw [hcompl] at h
    exact h
  have htot : M.card + N.card = B + 1 := by
    have h : M.card + N.card = (Finset.Icc 1 (B + 1)).card :=
      Finset.card_sdiff_add_card_eq_card hNsub
    rw [Nat.card_Icc] at h
    omega
  have hnat : B + 1 ≤ 2 * N.card + P.card + 1 := by omega
  have hreal : ((B + 1 : ℕ) : ℝ) ≤ 2 * (N.card : ℝ) + (P.card : ℝ) + 1 := by exact_mod_cast hnat
  linarith

end Collatz.Buchi.R3.F28a
