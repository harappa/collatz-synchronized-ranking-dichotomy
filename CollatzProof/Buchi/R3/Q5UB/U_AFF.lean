import CollatzProof.Buchi.R3.Q5UB.Defs

/-!
# Implementation of the module `U_AFF` of `R3/Q5UB`

Lemma 2 (the affine form and the bound on $\beta_t$). Proves its theorems with no gaps.

Outline of the proof:
* $r_t = (\prod_{j<t}A_{s_j})/2^t$ (`rW_eq`).
* The equality: induction on $t$. `step_spec` ($2\,g(y) = A_sy + b_s$ under `AllD2`) and $r_{t+1}\cdot b_{s_t}2^t/\prod_{i\le t}A_{s_i} = b_{s_t}/2$.
* The bound: the $j$-th term of $\beta_t$ is $(b_{s_j}/2)/r_{j+1}$, and $\lvert b_{s_j}\rvert \le b_{\max}$. The summation index is
  shifted to $j + 1 \in [1, t]$ (`sum_shift`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal Topology

namespace UAFF

/-- Under `AllD2`, the orbit of a positive point stays positive. -/
theorem iter_pos (m : ℕ) (g : FMap (2 ^ m)) (hd : AllD2 g) (z : ℕ) (hz : 1 ≤ z) :
    ∀ t, 1 ≤ g.step^[t] z := by
  intro t
  induction t with
  | zero => simpa using hz
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨β, hβ, -⟩ := hd (g.cls (g.step^[t] z))
    exact (g.step_spec _ ih hβ).2

/-- The shape of one step in $\mathbb Q$: $2\,g(y) = A_s y + b_s$ ($s = y \bmod M$). -/
theorem step_q (m : ℕ) (g : FMap (2 ^ m)) (hd : AllD2 g) (y : ℕ) (hy : 1 ≤ y) :
    (2 : ℚ) * ((g.step y : ℕ) : ℚ) = (g.coefA (g.cls y) : ℚ) * (y : ℚ) + (g.coefB (g.cls y) : ℚ) := by
  obtain ⟨β, hβ, hβd⟩ := hd (g.cls y)
  obtain ⟨h1, -⟩ := g.step_spec y hy hβ
  rw [g.coefA_of hβ, g.coefB_of hβ]
  rw [hβd] at h1
  have h2 : ((2 * (g.step y : ℤ) : ℤ) : ℚ) = (((β.A : ℤ) * (y : ℤ) + β.b : ℤ) : ℚ) := by
    rw [← h1]; push_cast; ring
  push_cast at h2
  exact h2

/-- The product of the multipliers $A$ is positive. -/
theorem prodA_pos {M : ℕ} (g : FMap M) (x t : ℕ) :
    0 < ∏ j ∈ Finset.range t, (g.coefA (g.cls (g.step^[j] x)) : ℚ) := by
  apply Finset.prod_pos
  intro j _
  have := g.one_le_coefA (g.cls (g.step^[j] x))
  exact_mod_cast (show 0 < g.coefA (g.cls (g.step^[j] x)) by omega)

/-- $r_t = (\prod_{j<t}A_{s_j})/2^t$. -/
theorem rW_eq {M : ℕ} (g : FMap M) (x t : ℕ) :
    rW g x t = (∏ j ∈ Finset.range t, (g.coefA (g.cls (g.step^[j] x)) : ℚ)) / 2 ^ t := by
  unfold rW
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]

theorem rW_pos {M : ℕ} (g : FMap M) (x t : ℕ) : 0 < rW g x t := by
  rw [rW_eq]
  exact div_pos (prodA_pos g x t) (by positivity)

/-- The $j$-th term of $\beta_t$ is $(b_{s_j}/2)/r_{j+1}$. -/
theorem term_eq {M : ℕ} (g : FMap M) (x j : ℕ) :
    (g.coefB (g.cls (g.step^[j] x)) : ℚ) * 2 ^ j /
        ∏ i ∈ Finset.range (j + 1), (g.coefA (g.cls (g.step^[i] x)) : ℚ) =
      ((g.coefB (g.cls (g.step^[j] x)) : ℚ) / 2) / rW g x (j + 1) := by
  rw [rW_eq]
  have hP := prodA_pos g x (j + 1)
  field_simp
  ring

/-- Shifting the summation index: $\sum_{j<t} f(j+1) = \sum_{j=1}^{t} f(j)$. -/
theorem sum_shift (f : ℕ → ℚ) (t : ℕ) :
    ∑ j ∈ Finset.range t, f (j + 1) = ∑ j ∈ Finset.Icc 1 t, f j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

/-- $\lvert b_s\rvert \le b_{\max}$ in $\mathbb Q$. -/
theorem abs_coefB_le {M : ℕ} (g : FMap M) (s : Fin M) :
    |(g.coefB s : ℚ)| ≤ (bmax g : ℚ) := by
  have h1 : (g.coefB s).natAbs ≤ bmax g :=
    Finset.le_sup (f := fun s : Fin M => (g.coefB s).natAbs) (Finset.mem_univ s)
  have h2 : |(g.coefB s : ℚ)| = (((g.coefB s).natAbs : ℕ) : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h2]
  exact_mod_cast h1

/-- The equality part. -/
theorem aff_eq (m : ℕ) (g : FMap (2 ^ m)) (hd : AllD2 g) (x : ℕ) (hx : 1 ≤ x) :
    ∀ t : ℕ, ((g.step^[t] x : ℕ) : ℚ) = rW g x t * ((x : ℚ) + betaW g x t) := by
  intro t
  induction t with
  | zero => simp [rW, betaW]
  | succ t ih =>
    have hy := iter_pos m g hd x hx t
    have hs := step_q m g hd (g.step^[t] x) hy
    rw [Function.iterate_succ_apply']
    have hr : rW g x (t + 1) = rW g x t * ((g.coefA (g.cls (g.step^[t] x)) : ℚ) / 2) := by
      unfold rW; rw [Finset.prod_range_succ]
    have hb : betaW g x (t + 1) = betaW g x t +
        ((g.coefB (g.cls (g.step^[t] x)) : ℚ) / 2) / rW g x (t + 1) := by
      unfold betaW; rw [Finset.sum_range_succ, term_eq]
    have hpos := rW_pos g x (t + 1)
    have key : rW g x (t + 1) * (((g.coefB (g.cls (g.step^[t] x)) : ℚ) / 2) / rW g x (t + 1)) =
        (g.coefB (g.cls (g.step^[t] x)) : ℚ) / 2 := by
      field_simp
    rw [hb, mul_add, mul_add, key, hr]
    linear_combination (1 / 2 : ℚ) * hs + ((g.coefA (g.cls (g.step^[t] x)) : ℚ) / 2) * ih

end UAFF

theorem lemma2 : lemma2_stmt := by
  intro m g hd x hx t
  refine ⟨UAFF.aff_eq m g hd x hx t, ?_⟩
  unfold betaW
  rw [show (∑ j ∈ Finset.Icc 1 t, 1 / rW g x j) = ∑ j ∈ Finset.range t, 1 / rW g x (j + 1) from
    (UAFF.sum_shift (fun j => 1 / rW g x j) t).symm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [UAFF.term_eq]
  have hpos := UAFF.rW_pos g x (j + 1)
  have hb := UAFF.abs_coefB_le g (g.cls (g.step^[j] x))
  rw [abs_div, abs_div, abs_of_pos hpos, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
  rw [div_div, mul_one_div, div_div]
  exact div_le_div_of_nonneg_right hb (by positivity)

end Collatz.Buchi.R3.Q5UB
