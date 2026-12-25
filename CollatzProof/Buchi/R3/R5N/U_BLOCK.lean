/-
Implementation of module `U_BLOCK` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (groups (iii)–(v)).


* `exists_short_block` (double Markov): for cut points $k_0 < \cdots < k_r$ such that the increment $d_j \le 0$ of $F$ on each block, there is a block whose
  length $\ell_j := k_{j+1} - k_j$ satisfies $\ell_j r \le 2L$ ($L := k_r - k_0$) and whose increment satisfies $4D \le d_j r$ ($D := F(k_r) - F(k_0)$).
* Proof (by contradiction):
  - If $D = 0$, then each $d_j = 0$ (a sum of nonpositive numbers is 0), so the second condition holds for every $j$, and $\ell_j r > 2L$ for every $j$.
    Summing gives $Lr > 2rL$, contradicting $L > 0$ (strict monotonicity) and $r \ge 1$.
  - If $D < 0$, then for each $j$, $4D\,\ell_jr + 2L\,d_jr < 8DL$ (if the first condition fails, the first term
    is $< 8DL$ and the second is $\le 0$; if the second condition fails, the second term is $< 8DL$ and the first
    is $\le 0$). Summing gives $4DLr + 2LDr < 8DLr$, that is, $0 < 2DLr$, contradicting $DLr < 0$. The counting
  in the written proof, "fewer than $r/2$ blocks are longer than twice the average, and fewer than $r/4$ blocks have increment
  smaller than $4/r$ times the total", is rewritten as one inequality of weighted sums (the same content).

-/
import CollatzProof.Buchi.R3.R5N.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UBLOCK

/-- The sum of the lengths (telescoping of differences of a monotone $k$). -/
lemma sum_len (r : ℕ) (k : ℕ → ℕ) (hk : Monotone k) :
    ∑ j ∈ Finset.range r, ((k (j + 1) - k j : ℕ) : ℝ) = ((k r - k 0 : ℕ) : ℝ) := by
  have h1 : ∀ j, ((k (j + 1) - k j : ℕ) : ℝ) = (k (j + 1) : ℝ) - (k j : ℝ) := fun j => by
    rw [Nat.cast_sub (hk (Nat.le_succ j))]
  simp_rw [h1]
  rw [Finset.sum_range_sub (fun j => (k j : ℝ)), Nat.cast_sub (hk (Nat.zero_le r))]

/-- The sum of the increments (telescoping). -/
lemma sum_inc (r : ℕ) (k : ℕ → ℕ) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range r, (F (k (j + 1)) - F (k j)) = F (k r) - F (k 0) :=
  Finset.sum_range_sub (fun j => F (k j)) r

end UBLOCK

/-- For cut points $k_0 < k_1 < \cdots < k_r$ such that the increment of $F$ on each block is at most 0, there
is a block of length at most twice the average whose increment is at least ($4/r$ times the total increment). -/
theorem exists_short_block (r : ℕ) (hr : 1 ≤ r) (k : ℕ → ℕ) (hk : StrictMono k) (F : ℕ → ℝ)
    (hneg : ∀ j < r, F (k (j + 1)) - F (k j) ≤ 0) :
    ∃ j < r, ((k (j + 1) - k j : ℕ) : ℝ) * r ≤ 2 * ((k r - k 0 : ℕ) : ℝ) ∧
      4 * (F (k r) - F (k 0)) ≤ (F (k (j + 1)) - F (k j)) * r := by
  have hsumℓ := UBLOCK.sum_len r k hk.monotone
  have hsumd := UBLOCK.sum_inc r k F
  have hLpos : (0 : ℝ) < ((k r - k 0 : ℕ) : ℝ) := by
    have h0r : k 0 < k r := hk (by omega)
    exact_mod_cast Nat.sub_pos_of_lt h0r
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hne : (Finset.range r).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  have hdnp : ∀ j ∈ Finset.range r, F (k (j + 1)) - F (k j) ≤ 0 :=
    fun j hj => hneg j (Finset.mem_range.1 hj)
  have hDle : F (k r) - F (k 0) ≤ 0 := by
    rw [← hsumd]; exact Finset.sum_nonpos hdnp
  by_contra hcon
  push Not at hcon
  rcases hDle.lt_or_eq with hDneg | hD0
  · -- $D < 0$: the inequality of weighted sums
    have key : ∀ j ∈ Finset.range r,
        4 * (F (k r) - F (k 0)) * (((k (j + 1) - k j : ℕ) : ℝ) * r) +
          2 * ((k r - k 0 : ℕ) : ℝ) * ((F (k (j + 1)) - F (k j)) * r) <
        8 * (F (k r) - F (k 0)) * ((k r - k 0 : ℕ) : ℝ) := by
      intro j hj
      have hjr := Finset.mem_range.1 hj
      have hdj := hneg j hjr
      have hℓnn : (0 : ℝ) ≤ ((k (j + 1) - k j : ℕ) : ℝ) * r := by positivity
      have hdr : (F (k (j + 1)) - F (k j)) * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hdj hrpos.le
      by_cases hA : ((k (j + 1) - k j : ℕ) : ℝ) * r ≤ 2 * ((k r - k 0 : ℕ) : ℝ)
      · have hB := hcon j hjr hA
        have h1 : 2 * ((k r - k 0 : ℕ) : ℝ) * ((F (k (j + 1)) - F (k j)) * r) <
            2 * ((k r - k 0 : ℕ) : ℝ) * (4 * (F (k r) - F (k 0))) :=
          mul_lt_mul_of_pos_left hB (by positivity)
        have h2 : 4 * (F (k r) - F (k 0)) * (((k (j + 1) - k j : ℕ) : ℝ) * r) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hℓnn
        nlinarith
      · push Not at hA
        have h1 : 4 * (F (k r) - F (k 0)) * (((k (j + 1) - k j : ℕ) : ℝ) * r) <
            4 * (F (k r) - F (k 0)) * (2 * ((k r - k 0 : ℕ) : ℝ)) :=
          mul_lt_mul_of_neg_left hA (by linarith)
        have h2 : 2 * ((k r - k 0 : ℕ) : ℝ) * ((F (k (j + 1)) - F (k j)) * r) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hdr
        nlinarith
    have hsum := Finset.sum_lt_sum_of_nonempty hne key
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.sum_mul, hsumℓ, hsumd, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hprod : (F (k r) - F (k 0)) * (((k r - k 0 : ℕ) : ℝ) * r) < 0 :=
      mul_neg_of_neg_of_pos hDneg (mul_pos hLpos hrpos)
    nlinarith
  · -- $D = 0$: each increment is 0, and the first condition fails on every block
    have hd0 : ∀ j ∈ Finset.range r, F (k (j + 1)) - F (k j) = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonpos hdnp).1 (by rw [hsumd, hD0])
      exact h
    have key : ∀ j ∈ Finset.range r,
        2 * ((k r - k 0 : ℕ) : ℝ) < ((k (j + 1) - k j : ℕ) : ℝ) * r := by
      intro j hj
      have hjr := Finset.mem_range.1 hj
      by_contra hA
      push Not at hA
      have hB := hcon j hjr hA
      rw [hd0 j hj, hD0] at hB
      simp at hB
    have hsum := Finset.sum_lt_sum_of_nonempty hne key
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, hsumℓ] at hsum
    nlinarith

end Collatz.Buchi.R3.R5N
