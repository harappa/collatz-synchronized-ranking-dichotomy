/-
Implementation of the module `U_FD` of `SRUp` and `SRUp.rho*_eq`.
The shared definitions are in `Defs.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Defs
import CollatzProof.Buchi.R3.SRUp.U_TR
import CollatzProof.Buchi.R3.SRUp.U_FG
import CollatzProof.Buchi.R3.LexMax.U_A2
import CollatzProof.Buchi.R3.LexMax.U_B3

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## U_FD -/

/-- The number of bad classes is $2^{m+1}\Pr(S_{m+1} + \delta(m+1) > 0)$ (`UA2.card_res_pred`). -/
theorem card_badSet (m : ℕ) (δ : ℝ) :
    ((badSet m δ).card : ℝ) = (2 : ℝ) ^ (m + 1) * tailPr (m + 1) (-(δ * ((m : ℝ) + 1))) := by
  classical
  set C : ℕ → Prop := fun a => 0 < (a : ℝ) * Real.log 3 - ((m + 1 : ℕ) : ℝ) * Real.log 2 + δ * ((m + 1 : ℕ) : ℝ)
    with hC
  have hbad : badSet m δ = (Finset.range (2 ^ (m + 1))).filter (fun w => C (oddCnt w (m + 1))) := by
    unfold badSet srTerm
    rfl
  have hcard := UA2.card_res_pred (m + 1) C
  rw [hbad, hcard]
  unfold tailPr
  have hP : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  rw [mul_div_cancel₀ _ hP.ne']
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  have hiff : C a ↔ (2 : ℝ) ^ (m + 1) * Real.exp (-(δ * ((m : ℝ) + 1))) < (3 : ℝ) ^ a := by
    have h3 : (0 : ℝ) < (3 : ℝ) ^ a := by positivity
    have hL : (0 : ℝ) < (2 : ℝ) ^ (m + 1) * Real.exp (-(δ * ((m : ℝ) + 1))) := by positivity
    rw [← Real.log_lt_log_iff hL h3, Real.log_mul hP.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
      Real.log_pow]
    simp only [hC]
    push_cast
    constructor <;> intro h <;> linarith
  by_cases hca : C a
  · have h' := hiff.1 hca
    simp only [hca, h', ↓reduceIte]
  · have h' : ¬ ((2 : ℝ) ^ (m + 1) * Real.exp (-(δ * ((m : ℝ) + 1))) < (3 : ℝ) ^ a) := fun h => hca (hiff.2 h)
    simp only [hca, h', ↓reduceIte]

theorem sr_fail_subset (m : ℕ) (δ : ℝ) (D : ℕ) (hδ : 0 < δ) (hD : 1 / δ ≤ (D : ℝ)) :
    ∃ B : ℕ, EPrec (srRel m δ D) ⊆ {x | x % 2 ^ (m + 1) ∈ badSet m δ} ∪ Set.Iic B := by
  classical
  have hB : ∀ w : ℕ, ∃ B : ℕ, goodCls m δ D w → ∀ x, B < x → x % 2 ^ (m + 1) = w % 2 ^ (m + 1) →
      srRel m δ D (Collatz.Buchi.T x) x := by
    intro w
    by_cases hw : goodCls m δ D w
    · obtain ⟨B, hB⟩ := sr_good_eventually m δ D w hw
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose Bf hBf using hB
  refine ⟨(Finset.range (2 ^ (m + 1))).sup Bf, ?_⟩
  rintro x ⟨-, hx⟩
  set w0 := x % 2 ^ (m + 1) with hw0
  have hw0lt : w0 < 2 ^ (m + 1) := Nat.mod_lt _ (by positivity)
  by_cases hg : goodCls m δ D w0
  · right
    have hle : x ≤ Bf w0 := by
      by_contra hcon
      exact hx (hBf w0 hg x (lt_of_not_ge hcon) (by rw [hw0, Nat.mod_mod]))
    exact hle.trans (Finset.le_sup (Finset.mem_range.2 hw0lt))
  · left
    have := sr_bad_pos m δ D hδ hD w0 hg
    show w0 ∈ badSet m δ
    unfold badSet
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hw0lt, this⟩

theorem sr_fail : sr_fail_stmt := by
  intro m δ D hm hδ hδ' hD
  obtain ⟨B, hsub⟩ := sr_fail_subset m δ D hδ hD
  set F := badSet m δ with hF
  have hFlt : ∀ r ∈ F, r < 2 ^ (m + 1) := by
    intro r hr
    rw [hF] at hr
    unfold badSet at hr
    exact Finset.mem_range.1 (Finset.mem_filter.1 hr).1
  apply UB3.UDLeR_of_bound _ _ ((F.card : ℝ) + B + 1)
  intro X
  have h1 := UB3.cnt_le_of_subset_union _ _ _ hsub X
  have h2 := (UB3.cnt_periodic_real (2 ^ (m + 1)) Nat.one_le_two_pow F hFlt X).2
  have h3 := UB3.cnt_Iic_le B X
  have hcard := card_badSet m δ
  have hP : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have hfrac : (F.card : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) = tailPr (m + 1) (-(δ * ((m : ℝ) + 1))) := by
    rw [hF, hcard]; push_cast; field_simp
  rw [hfrac] at h2
  have h1r : (cnt (EPrec (srRel m δ D)) X : ℝ) ≤
      (cnt {x | x % 2 ^ (m + 1) ∈ F} X : ℝ) + (cnt (Set.Iic B) X : ℝ) := by exact_mod_cast h1
  have h3r : (cnt (Set.Iic B) X : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast h3
  linarith

end Collatz.Buchi.R3.SRUp
