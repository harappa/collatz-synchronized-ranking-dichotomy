import CollatzProof.Buchi.R3.Q5UB.Defs

/-!
# Implementation of the module `U_WSUM` of `R3/Q5UB`

The sum of the entries of a matrix power and the sum of walk weights.

Route of the proof: write the row sum $\sum_v (P^n)_{uv}$ as a sum of products over the sequences of $n$ vertices following the start $u$ (induction on $n$,
with $P^{n+1} = P\,P^n$ and `Fin.consEquiv`, which splits the sum by the first vertex of the sequence). Summing also over the start gives `zsum_eq_paths`.
For $P_\beta$ the product is nonzero only when all neighbours are edges, and then the product is the weight of the walk (`zsum_Pw`).
For the matrix restricted to a component, embed the sequences of vertices of the component into the sequences of vertices of `Fin M`; the image
is the set of sequences all of whose vertices are in the component (`zsum_PwC`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal Topology

namespace UWSUM

/-- Split the sum over sequences of length $n+1$ into a double sum over the first vertex and the rest of the sequence. -/
theorem sum_fun_succ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (F : (Fin (n + 1) → ι) → ℝ) :
    ∑ w : Fin (n + 1) → ι, F w = ∑ a : ι, ∑ w : Fin n → ι, F (Fin.cons a w) := by
  rw [← Fintype.sum_prod_type (f := fun p : ι × (Fin n → ι) => F (Fin.cons p.1 p.2))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => ι)) _ _ (fun _ => rfl)).symm

/-- A row sum is the sum of products over the sequences of length $n$ starting from $u$. -/
theorem row_sum_eq_paths {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (n : ℕ) (u : ι) :
    ∑ v, (P ^ n) u v = ∑ w : Fin n → ι,
      ∏ j : Fin n, P ((Fin.cons u w : Fin (n + 1) → ι) j.castSucc)
        ((Fin.cons u w : Fin (n + 1) → ι) j.succ) := by
  induction n generalizing u with
  | zero =>
    simp [Matrix.one_apply]
  | succ k ih =>
    have hL : ∑ v, (P ^ (k + 1)) u v = ∑ x, P u x * ∑ v, (P ^ k) x v := by
      simp only [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    rw [hL, sum_fun_succ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fin.prod_univ_succ]
    congr 1

open Classical in
/-- The product of the entries of $P_\beta$ along a sequence is the weight if it is a walk, and 0 otherwise. -/
theorem prod_Pw {M : ℕ} (g : FMap M) (β : ℝ) (n : ℕ) (w : Fin (n + 1) → Fin M) :
    ∏ j : Fin n, Pw g β (w j.castSucc) (w j.succ) = if IsWalkF g n w then wtW g β n w else 0 := by
  by_cases h : IsWalkF g n w
  · rw [ite_eq_left h]
    unfold wtW
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold Pw
    rw [ite_eq_left (h j)]
  · rw [ite_eq_right h]
    unfold IsWalkF at h
    push Not at h
    obtain ⟨j, hj⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    unfold Pw
    rw [ite_eq_right hj]

end UWSUM

open UWSUM in
/-- For a general matrix, $\mathbf 1^\top P^n\mathbf 1 = \sum_w\prod_{j<n}P_{w_j w_{j+1}}$. -/
theorem zsum_eq_paths {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (n : ℕ) :
    Zsum P n = ∑ w : Fin (n + 1) → ι, ∏ j : Fin n, P (w j.castSucc) (w j.succ) := by
  unfold Zsum
  rw [sum_fun_succ (fun w : Fin (n + 1) → ι => ∏ j : Fin n, P (w j.castSucc) (w j.succ))]
  exact Finset.sum_congr rfl fun u _ => row_sum_eq_paths P n u

open Classical in
open UWSUM in
theorem zsum_Pw {M : ℕ} (g : FMap M) (β : ℝ) (n : ℕ) :
    Zsum (Pw g β) n = ∑ w : Fin (n + 1) → Fin M, if IsWalkF g n w then wtW g β n w else 0 := by
  rw [zsum_eq_paths]
  exact Finset.sum_congr rfl fun w _ => prod_Pw g β n w

open Classical in
open UWSUM in
theorem zsum_PwC {M : ℕ} (g : FMap M) (β : ℝ) (s₀ : Fin M) (n : ℕ) :
    Zsum (PwC g β s₀) n = ∑ w : Fin (n + 1) → Fin M,
      if IsWalkF g n w ∧ ∀ j, SameComp g (w j) s₀ then wtW g β n w else 0 := by
  rw [zsum_eq_paths]
  -- The right side: rewrite as a sum over the sequences inside the component, and turn each term back into a product of entries of $P_\beta$.
  have hR : (∑ w : Fin (n + 1) → Fin M,
      if IsWalkF g n w ∧ ∀ j, SameComp g (w j) s₀ then wtW g β n w else 0) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) → Fin M => ∀ j, SameComp g (w j) s₀),
        ∏ j : Fin n, Pw g β (w j.castSucc) (w j.succ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [prod_Pw g β n w]
    by_cases hC : ∀ j, SameComp g (w j) s₀
    · by_cases hW : IsWalkF g n w
      · rw [ite_eq_left ⟨hW, hC⟩, ite_eq_left hC, ite_eq_left hW]
      · rw [ite_eq_right (fun h => hW h.1), ite_eq_left hC, ite_eq_right hW]
    · rw [ite_eq_right (fun h => hC h.2), ite_eq_right hC]
  rw [hR]
  refine Finset.sum_nbij (fun w : Fin (n + 1) → Comp g s₀ => fun j => (w j).1) ?_ ?_ ?_ ?_
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j => (w j).2
  · intro w₁ _ w₂ _ h
    funext j
    exact Subtype.ext (congrFun h j)
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
    exact ⟨fun j => ⟨w j, hw j⟩, by simp, rfl⟩
  · intro w _
    rfl

end Collatz.Buchi.R3.Q5UB
