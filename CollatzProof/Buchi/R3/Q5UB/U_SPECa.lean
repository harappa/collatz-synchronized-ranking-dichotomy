import CollatzProof.Buchi.R3.Q5UB.Defs

/-!
# Implementation of the module `U_SPECa` of `R3/Q5UB`

Nonnegativity and submultiplicativity of the walk sums $Z_n = \mathbf 1^\top P^n\mathbf 1$ of a nonnegative matrix, and, from Gelfand's formula,
$Z_n^{1/n} \to \rho(P)$.

Route of the proof: let $Q$ be $P$ mapped to a complex matrix, and $\lVert\cdot\rVert$ the operator norm on $\ell^\infty$ (the maximum of the row sums of
absolute values, a local instance); since $P$ is nonnegative, $\lVert Q^n\rVert \le Z_n \le \max(\lvert\iota\rvert, 1)\lVert Q^n\rVert$.
By Gelfand's formula (Mathlib's `spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius`),
$\lVert Q^n\rVert^{1/n} \to \rho$ and $\max(\lvert\iota\rvert, 1)^{1/n} \to 1$; squeeze.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal Topology

namespace USPECa

/-- The entries of the powers of a nonnegative matrix are nonnegative. -/
theorem pow_entry_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (n : ℕ) : ∀ u v, 0 ≤ (P ^ n) u v := by
  induction n with
  | zero =>
    intro u v
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro u v
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (ih u w) (hP w v)

/-- A row sum is at most the total sum (nonnegative). -/
theorem row_le_zsum {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (n : ℕ) (w : ι) : ∑ v, (P ^ n) w v ≤ Zsum P n := by
  unfold Zsum
  exact Finset.single_le_sum (f := fun w => ∑ v, (P ^ n) w v)
    (fun i _ => Finset.sum_nonneg fun j _ => pow_entry_nonneg P hP n i j) (Finset.mem_univ w)

end USPECa

open USPECa in
theorem zsum_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (n : ℕ) : 0 ≤ Zsum P n := by
  unfold Zsum
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => pow_entry_nonneg P hP n u v

open USPECa in
/-- Submultiplicativity $Z_{a+b} \le Z_aZ_b$ (nonnegative matrices). -/
theorem zsum_submul {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (a b : ℕ) : Zsum P (a + b) ≤ Zsum P a * Zsum P b := by
  have key : Zsum P (a + b) = ∑ u, ∑ w, (P ^ a) u w * ∑ v, (P ^ b) w v := by
    simp only [Zsum, pow_add, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  rw [key]
  calc ∑ u, ∑ w, (P ^ a) u w * ∑ v, (P ^ b) w v
      ≤ ∑ u, ∑ w, (P ^ a) u w * Zsum P b := by
        gcongr with u _ w _
        · exact pow_entry_nonneg P hP a u w
        · exact row_le_zsum P hP b w
    _ = Zsum P a * Zsum P b := by
        rw [show Zsum P a = ∑ u, ∑ w, (P ^ a) u w from rfl, Finset.sum_mul]
        simp_rw [Finset.sum_mul]

namespace USPECa

section Norm

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The power of the matrix mapped to a complex matrix is the image of the power. -/
theorem map_pow_ofReal {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (n : ℕ) :
    (P.map (fun r : ℝ => (r : ℂ))) ^ n = (P ^ n).map (fun r : ℝ => (r : ℂ)) :=
  (Matrix.map_pow P Complex.ofRealHom n).symm

/-- A row sum is the row sum of the $\ell^\infty$ operator norm of the mapped power (nonnegative). -/
theorem row_eq_nnnorm {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (n : ℕ) (u : ι) :
    ∑ v, (P ^ n) u v = ((∑ j, ‖((P ^ n).map (fun r : ℝ => (r : ℂ))) u j‖₊ : NNReal) : ℝ) := by
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply, coe_nnnorm, Complex.norm_of_nonneg (pow_entry_nonneg P hP n u j)]

/-- $\lVert Q^n\rVert \le Z_n$. -/
theorem norm_pow_le_zsum {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (n : ℕ) :
    ‖(P.map (fun r : ℝ => (r : ℂ))) ^ n‖ ≤ Zsum P n := by
  have hZ : 0 ≤ Zsum P n := by
    unfold Zsum
    exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => pow_entry_nonneg P hP n u v
  rw [map_pow_ofReal, Matrix.linfty_opNorm_def, ← Real.coe_toNNReal _ hZ, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe, ← row_eq_nnnorm P hP n i, Real.coe_toNNReal _ hZ]
  exact row_le_zsum P hP n i

/-- $Z_n \le \lvert\iota\rvert\,\lVert Q^n\rVert$. -/
theorem zsum_le_card_mul {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) (n : ℕ) :
    Zsum P n ≤ (Fintype.card ι : ℝ) * ‖(P.map (fun r : ℝ => (r : ℂ))) ^ n‖ := by
  rw [map_pow_ofReal, Matrix.linfty_opNorm_def]
  unfold Zsum
  calc ∑ u, ∑ v, (P ^ n) u v
      ≤ ∑ _u : ι, ((Finset.univ.sup fun i =>
          ∑ j, ‖((P ^ n).map (fun r : ℝ => (r : ℂ))) i j‖₊ : NNReal) : ℝ) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [row_eq_nnnorm P hP n u, NNReal.coe_le_coe]
        exact Finset.le_sup (f := fun i => ∑ j, ‖((P ^ n).map (fun r : ℝ => (r : ℂ))) i j‖₊)
          (Finset.mem_univ u)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The main part (under the local instance). -/
theorem root_tendsto_aux {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) :
    Filter.Tendsto (fun n : ℕ => (ENNReal.ofReal (Zsum P n)) ^ (1 / (n : ℝ))) Filter.atTop
      (𝓝 (rhoR P)) := by
  have hZ : ∀ n, 0 ≤ Zsum P n := fun n => by
    unfold Zsum
    exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => pow_entry_nonneg P hP n u v
  have hG := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius
    (P.map (fun r : ℝ => (r : ℂ)))
  set C : ℝ := max (Fintype.card ι : ℝ) 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := by linarith
  have hCt : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (C ^ (1 / (n : ℝ)))) Filter.atTop
      (𝓝 1) := by
    have h := (tendsto_const_nhds (x := C)).rpow (tendsto_one_div_atTop_nhds_zero_nat)
      (Or.inl (by linarith))
    rw [Real.rpow_zero] at h
    simpa using ENNReal.tendsto_ofReal h
  have hUp := ENNReal.Tendsto.mul hCt (Or.inl one_ne_zero) hG (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hUp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hG hUp (fun n => ?_) (fun n => ?_)
  · have hp : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    show ENNReal.ofReal (‖(P.map (fun r : ℝ => (r : ℂ))) ^ n‖ ^ (1 / (n : ℝ))) ≤
      (ENNReal.ofReal (Zsum P n)) ^ (1 / (n : ℝ))
    rw [ENNReal.ofReal_rpow_of_nonneg (hZ n) hp]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (norm_nonneg _) (norm_pow_le_zsum P hP n) hp)
  · have hp : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    show (ENNReal.ofReal (Zsum P n)) ^ (1 / (n : ℝ)) ≤
      ENNReal.ofReal (C ^ (1 / (n : ℝ))) *
        ENNReal.ofReal (‖(P.map (fun r : ℝ => (r : ℂ))) ^ n‖ ^ (1 / (n : ℝ)))
    rw [ENNReal.ofReal_rpow_of_nonneg (hZ n) hp, ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow hC0 (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hZ n) ?_ hp)
    calc Zsum P n ≤ (Fintype.card ι : ℝ) * ‖(P.map (fun r : ℝ => (r : ℂ))) ^ n‖ :=
          zsum_le_card_mul P hP n
      _ ≤ C * ‖(P.map (fun r : ℝ => (r : ℂ))) ^ n‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

end Norm

end USPECa

/-- $Z_n^{1/n} \to \rho(P)$ (nonnegative matrices; Gelfand's formula and $\lVert P^n\rVert_\infty \le Z_n \le \lvert\iota\rvert
\lVert P^n\rVert_\infty$). -/
theorem zsum_root_tendsto {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ∀ u v, 0 ≤ P u v) :
    Filter.Tendsto (fun n : ℕ => (ENNReal.ofReal (Zsum P n)) ^ (1 / (n : ℝ))) Filter.atTop
      (𝓝 (rhoR P)) :=
  USPECa.root_tendsto_aux P hP

end Collatz.Buchi.R3.Q5UB
