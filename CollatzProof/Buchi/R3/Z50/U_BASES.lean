/-
The module `U_BASES` of `R3/Z50` (part of the proof of `Z50.claimA_stmt` and `Z50.claimB_stmt`).
It builds on the modules imported below.
-/
import CollatzProof.Buchi.R3.Z50.Statements
import CollatzProof.Buchi.R3.Z50.Defs
import CollatzProof.Buchi.R3.Z50.U_BASEW

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z50

open Collatz.Buchi
open Filter Topology

/-- $\mu_b(n) = \mathrm{normalize}(c_b(n))$ (for all $n$; for short $n$ both sides are the zero tuple). -/
theorem mu_eq_nrm (b n : ℕ) (hb : 1 ≤ b) : mu b n = nrm (fun u => (cnt b n u : ℝ)) := by
  funext u
  unfold mu nrm
  rw [← Nat.cast_sum, sum_cnt b n hb]

/-- The normalization of a nonnegative tuple with positive total is a point of the simplex. -/
theorem nrm_mem_splx (b : ℕ) (c : (Fin b → Bool) → ℝ) (h0 : ∀ u, 0 ≤ c u) (hs : 0 < ∑ u, c u) :
    nrm c ∈ Splx b := by
  refine ⟨fun u => div_nonneg (h0 u) hs.le, ?_⟩
  simp only [nrm]
  rw [← Finset.sum_div, div_self hs.ne']

/-- If $\ell(n) \ge b$, then $\mu_b(n) \in \Delta$. -/
theorem mu_mem_splx (b n : ℕ) (hb : 1 ≤ b) (hn : b ≤ (wd n).length) : mu b n ∈ Splx b := by
  rw [mu_eq_nrm b n hb]
  apply nrm_mem_splx
  · intro u; exact Nat.cast_nonneg _
  · rw [← Nat.cast_sum, sum_cnt b n hb]
    exact_mod_cast (by omega : 0 < (wd n).length + 1 - b)

/-- The written proof's $M_1 = \Delta$. -/
theorem minv_zero_iff (p : (Fin 1 → Bool) → ℝ) : p ∈ Minv 0 ↔ p ∈ Splx 1 := by
  have hcs : ∀ (v : Fin 0 → Bool) (a : Bool), (Fin.cons a v : Fin 1 → Bool) = Fin.snoc v a := by
    intro v a; funext i; fin_cases i; rfl
  constructor
  · intro h; exact h.1
  · intro h
    exact ⟨h, fun v => Finset.sum_congr rfl (fun a _ => by rw [hcs v a])⟩

/-- The written proof's $M_2 = \{\mu \in \Delta : \mu(01) = \mu(10)\}$. -/
theorem minv_one_iff (p : (Fin 2 → Bool) → ℝ) :
    p ∈ Minv 1 ↔ p ∈ Splx 2 ∧ p ![false, true] = p ![true, false] := by
  have hc : ∀ a x : Bool, (Fin.cons a ![x] : Fin 2 → Bool) = ![a, x] := by decide
  have hs : ∀ a x : Bool, (Fin.snoc ![x] a : Fin 2 → Bool) = ![x, a] := by decide
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    have := h ![false]
    simp only [Fintype.sum_bool, hc, hs] at this
    linarith
  · rintro ⟨hp, heq⟩
    refine ⟨hp, fun v => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, v = ![x] := ⟨v 0, by funext i; fin_cases i; rfl⟩
    simp only [Fintype.sum_bool, hc, hs]
    cases x <;> linarith

/-- The componentwise form of a tuple for $b = 1$. -/
theorem eta1 {α : Type} (c : (Fin 1 → Bool) → α) : c = vec1 (c (fun _ => false)) (c (fun _ => true)) := by
  funext u
  obtain ⟨x, rfl⟩ : ∃ x, u = fun _ => x := ⟨u 0, by funext i; fin_cases i; rfl⟩
  cases x <;> rfl

/-- The componentwise form of a tuple for $b = 2$ (the orientation of `Fin.cons` and `![…]` was checked in a trial). -/
theorem eta2 {α : Type} (c : (Fin 2 → Bool) → α) :
    c = vec2 (c ![false, false]) (c ![false, true]) (c ![true, false]) (c ![true, true]) := by
  funext u
  obtain ⟨x, y, rfl⟩ : ∃ x y, u = ![x, y] := ⟨u 0, u 1, by funext i; fin_cases i <;> rfl⟩
  cases x <;> cases y <;> rfl

/-- Exchanging `vec1` with the cast to the reals. -/
theorem cast_vec1 (x0 x1 : ℕ) : (fun u => ((vec1 x0 x1 u : ℕ) : ℝ)) = vec1 (x0 : ℝ) (x1 : ℝ) := by
  funext u
  simp only [vec1]
  split_ifs <;> rfl

/-- Exchanging `vec2` with the cast to the reals. -/
theorem cast_vec2 (x00 x01 x10 x11 : ℕ) :
    (fun u => ((vec2 x00 x01 x10 x11 u : ℕ) : ℝ)) = vec2 (x00 : ℝ) (x01 : ℝ) (x10 : ℝ) (x11 : ℝ) := by
  funext u
  simp only [vec2]
  split_ifs <;> rfl

/-- The componentwise form of $e_1$. -/
theorem onesI_one : (fun u => (onesI 1 u : ℝ)) = vec1 0 1 := by
  funext u
  obtain ⟨x, rfl⟩ : ∃ x, u = fun _ => x := ⟨u 0, by funext i; fin_cases i; rfl⟩
  cases x
  · have : onesI 1 (fun _ => false) = 0 := by decide
    simp [this, vec1]
  · have : onesI 1 (fun _ => true) = 1 := by decide
    simp [this, vec1]

/-- The componentwise form of $e_{11}$. -/
theorem onesI_two : (fun u => (onesI 2 u : ℝ)) = vec2 0 0 0 1 := by
  funext u
  obtain ⟨x, y, rfl⟩ : ∃ x y, u = ![x, y] := ⟨u 0, u 1, by funext i; fin_cases i <;> rfl⟩
  cases x <;> cases y
  · have : onesI 2 ![false, false] = 0 := by decide
    simp [this, vec2]
  · have : onesI 2 ![false, true] = 0 := by decide
    simp [this, vec2]
  · have : onesI 2 ![true, false] = 0 := by decide
    simp [this, vec2]
  · have : onesI 2 ![true, true] = 1 := by decide
    simp [this, vec2]

/-- Normalization does not change under multiplication by a nonzero constant. -/
theorem nrm_smul {ι : Type} [Fintype ι] (c : ι → ℝ) (t : ℝ) (ht : t ≠ 0) :
    nrm (fun u => t * c u) = nrm c := by
  funext u
  simp only [nrm]
  rw [← Finset.mul_sum]
  by_cases hs : ∑ v, c v = 0
  · simp [hs]
  · rw [mul_div_mul_left _ _ ht]

/-- $\mathrm{nor}(0, z) = \delta_1$ ($z \ne 0$). -/
theorem nor1_zero_left (z : ℝ) (hz : z ≠ 0) : nor1 0 z = nor1 0 1 := by
  have h : vec1 (0 : ℝ) z = fun u => z * vec1 (0 : ℝ) 1 u := by
    funext u; simp only [vec1]; split_ifs <;> ring
  unfold nor1
  rw [h, nrm_smul _ z hz]

/-- $\mathrm{nor}(0, 0, z) = \delta_{11}$ ($z \ne 0$). -/
theorem nor2_zero_zero (z : ℝ) (hz : z ≠ 0) : nor2 0 0 z = nor2 0 0 1 := by
  have h : vec2 (0 : ℝ) 0 0 z = fun u => z * vec2 (0 : ℝ) 0 0 1 u := by
    funext u; simp only [vec2]; split_ifs <;> ring
  unfold nor2
  rw [h, nrm_smul _ z hz]

/-- $\mathrm{nor}(x, z) \in M_1$ ($x \ge 0$, $z > 0$). -/
theorem nor1_mem (x z : ℝ) (hx : 0 ≤ x) (hz : 0 < z) : nor1 x z ∈ Minv 0 := by
  rw [minv_zero_iff]
  apply nrm_mem_splx
  · intro u; simp only [vec1]; split_ifs <;> linarith
  · have h1 : ∀ u ∈ Finset.univ, 0 ≤ vec1 x z u := by
      intro u _; simp only [vec1]; split_ifs <;> linarith
    have h2 := Finset.single_le_sum h1 (Finset.mem_univ (fun _ => true))
    have h3 : vec1 x z (fun _ => true) = z := by simp [vec1]
    linarith

/-- $\mathrm{nor}(x, y, z) := \mathrm{normalize}(x, y, y, z) \in M_2$ ($x, y \ge 0$, $z > 0$). -/
theorem nor2_mem (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) : nor2 x y z ∈ Minv 1 := by
  rw [minv_one_iff]
  refine ⟨?_, ?_⟩
  · apply nrm_mem_splx
    · intro u; simp only [vec2]; split_ifs <;> linarith
    · have h1 : ∀ u ∈ Finset.univ, 0 ≤ vec2 x y y z u := by
        intro u _; simp only [vec2]; split_ifs <;> linarith
      have h2 := Finset.single_le_sum h1 (Finset.mem_univ ![true, true])
      have h3 : vec2 x y y z ![true, true] = z := by simp [vec2]
      linarith
  · simp [nor2, nrm, vec2]

end Collatz.Buchi.R3.Z50
