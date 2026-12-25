/-
Implementation of module `U_Count`, shared by the base theorem `TransCh.transCh` and the mirror lemmas (`ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`).
It imports the upstream module `U_ChainA`.


Written proof: the remark after the definition of chain-sparseness ("a subset is chain-sparse with the same rate, a finite union is
chain-sparse with the sum of the rates"), and the counting in the proof of Theorem `TransCh.transCh` (a $B$ with $B+1 > 2\Phi(B+1)+1$
from $\Phi(t)/t \to 0$; the map $k \mapsto k+1$ sends indices outside $N$ into $N$, so $B + 1 \le 2\#N + 1$).
-/
import CollatzProof.Buchi.R3.TransCh.Statements
import CollatzProof.Buchi.R3.TransCh.U_ChainA

set_option autoImplicit false

namespace Collatz.Buchi.R3.TransCh

open Collatz.Buchi

/-- The proof of `TransCh.transCh` in the paper: if $\Phi(t)/t \to 0$, there is $B$ with $B + 1 > 2\Phi(B+1) + 1$
(take $t$ with $\Phi(t)/t < 1/3$ and $t \ge 3$, and $B := t - 1$; the sign of $\Phi$ does not matter). -/
theorem exists_B_of_tendsto {Φ : ℕ → ℝ}
    (h : Filter.Tendsto (fun t : ℕ => Φ t / (t : ℝ)) Filter.atTop (nhds 0)) :
    ∃ B : ℕ, 2 * Φ (B + 1) + 1 < (B : ℝ) + 1 := by
  have hev : ∀ᶠ t : ℕ in Filter.atTop, Φ t / (t : ℝ) < 1 / 3 :=
    h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
  obtain ⟨t, hlt, ht3⟩ := (hev.and (Filter.eventually_ge_atTop 3)).exists
  refine ⟨t - 1, ?_⟩
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  rw [div_lt_iff₀ htpos] at hlt
  have ht1 : t - 1 + 1 = t := by omega
  have hcast : ((t - 1 : ℕ) : ℝ) + 1 = t := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    ring
  rw [ht1, hcast]
  have h3 : (3 : ℝ) ≤ t := by exact_mod_cast ht3
  linarith

/-- The counting in the proof of `TransCh.transCh` in the paper: an index $k$ of $[1, B]$ outside $N$ has $k + 1 \in N$, so
$[1, B] \subseteq N \cup (N - 1)$, hence $B \le 2\#N$. -/
theorem count_shift (N : Finset ℕ) (B : ℕ) (hN : N ⊆ Finset.Icc 1 (B + 1))
    (hstep : ∀ k, 1 ≤ k → k ≤ B → k ∉ N → k + 1 ∈ N) : B + 1 ≤ 2 * N.card + 1 := by
  -- The hypothesis $N \subseteq [1, B+1]$ is not needed for this counting (kept in the type).
  have _ := hN
  have hsub : Finset.Icc 1 B ⊆ N ∪ N.image (fun k => k - 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_union, Finset.mem_image]
    by_cases hkN : k ∈ N
    · exact Or.inl hkN
    · exact Or.inr ⟨k + 1, hstep k hk.1 hk.2 hkN, by omega⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le N (N.image (fun k => k - 1))
  have h3 : (N.image (fun k => k - 1)).card ≤ N.card := Finset.card_image_le
  rw [Nat.card_Icc] at h1
  omega

/-- The remark in the paper: a finite union is chain-sparse with the sum of the rates. Cover $s$ by the union of subsets $s_i$, one for each $H_i$. -/
theorem chainSparse_sum {D : ℕ} {ι : Type} [Fintype ι] (H : ι → ℕ → ℕ → Prop) (φ : ι → ℕ → ℝ)
    (hH : ∀ i, ChainSparse D (φ i) (H i)) :
    ChainSparse D (fun t => ∑ i, φ i t) (fun y x => ∃ i, H i y x) := by
  classical
  refine ⟨fun t => Finset.sum_nonneg (fun i _ => (hH i).1 t), ?_, ?_⟩
  · have hfun : (fun t : ℕ => (∑ i, φ i t) / (t : ℝ)) = fun t => ∑ i, φ i t / (t : ℝ) := by
      funext t
      rw [Finset.sum_div]
    rw [hfun]
    have hlim := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => (hH i).2.1)
    simpa using hlim
  · intro x t y ht hy s hs hsH
    let si : ι → Finset ℕ := fun i => s.filter (fun k => H i (y k) x)
    have hcov : s ⊆ Finset.univ.biUnion si := by
      intro k hk
      obtain ⟨i, hi⟩ := hsH k hk
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hk, hi⟩⟩
    have hci : ∀ i, ((si i).card : ℝ) ≤ φ i t := fun i =>
      (hH i).2.2 x t y ht hy (si i) ((Finset.filter_subset _ _).trans hs)
        (fun k hk => (Finset.mem_filter.mp hk).2)
    have hc1 : s.card ≤ ∑ i, (si i).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    calc (s.card : ℝ) ≤ ((∑ i, (si i).card : ℕ) : ℝ) := by exact_mod_cast hc1
      _ = ∑ i, ((si i).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ i, φ i t := Finset.sum_le_sum (fun i _ => hci i)

/-- The remark in the paper: a subset is chain-sparse with the same rate. -/
theorem chainSparse_mono {D : ℕ} {φ : ℕ → ℝ} {H H' : ℕ → ℕ → Prop} (h : ChainSparse D φ H)
    (hsub : ∀ y x, H' y x → H y x) : ChainSparse D φ H' :=
  ⟨h.1, h.2.1, fun x t y ht hy s hs hsH => h.2.2 x t y ht hy s hs (fun k hk => hsub _ _ (hsH k hk))⟩

/-- The points of the chain lie in $F_D$, so it suffices to check the condition on cells for $H \cap F_D$. -/
theorem chainSparse_of_FD {D : ℕ} {φ : ℕ → ℝ} {H : ℕ → ℕ → Prop}
    (h : ChainSparse D φ (fun y x => H y x ∧ FD D y x)) : ChainSparse D φ H :=
  ⟨h.1, h.2.1, fun x t y ht hy s hs hsH => h.2.2 x t y ht hy s hs (fun k hk => by
    have hk' := Finset.mem_Icc.mp (hs hk)
    exact ⟨hsH k hk, isChain_FD hy k hk'.1 hk'.2⟩)⟩

/-- The rate may be replaced by a larger one (when it is nonnegative and $\psi(t)/t \to 0$). -/
theorem chainSparse_rate_mono {D : ℕ} {φ ψ : ℕ → ℝ} {H : ℕ → ℕ → Prop} (h : ChainSparse D φ H)
    (hle : ∀ t, φ t ≤ ψ t) (hψ0 : ∀ t, 0 ≤ ψ t)
    (hψ : Filter.Tendsto (fun t : ℕ => ψ t / (t : ℝ)) Filter.atTop (nhds 0)) :
    ChainSparse D ψ H :=
  ⟨hψ0, hψ, fun x t y ht hy s hs hsH => (h.2.2 x t y ht hy s hs hsH).trans (hle t)⟩

end Collatz.Buchi.R3.TransCh
