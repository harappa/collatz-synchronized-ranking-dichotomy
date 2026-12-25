/-
Implementation of the module `U_MAIN` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).

Route: the shift $m = d + 2$ (`Filter.tendsto_add_atTop_iff_nat 2`), monotonicity of proportions
(`ratio_mono`) and each transfer (for bad tuples the contrapositive of `hasINFSink_of_gINFSink`, for good tuples
`gSinkLarge_of_uniqueHSinkLarge`, `uniqueSinkLarge_of_gSinkLarge`, for $\mu'$ `reach_of_gReach`),
`ratio_eq_prθ` and locality, and squeezing (the other side is that proportions lie in $[0, 1]$). `oddCls m` has $2^m/2$ elements.
-/
import CollatzProof.Buchi.R3.Z41.Statements
import CollatzProof.Buchi.R3.Z41.U_RATIO
import CollatzProof.Buchi.R3.Z41.U_PROB
import CollatzProof.Buchi.R3.Z41.U_PAIR
import CollatzProof.Buchi.R3.Z41.U_MODEL
import CollatzProof.Buchi.R3.Z41.U_CYCa
import CollatzProof.Buchi.R3.Z41.U_ZB
import CollatzProof.Buchi.R3.Z41.U_ZC

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

namespace UMAIN

/-- `Fin (2e)` has exactly $e$ odd elements. -/
theorem card_odd_fin (e : ℕ) :
    (Finset.univ.filter fun t : Fin (2 * e) => (t : ℕ) % 2 = 1).card = e := by
  have hset : (Finset.univ.filter fun t : Fin (2 * e) => (t : ℕ) % 2 = 1) =
      (Finset.univ : Finset (Fin e)).image
        (fun i : Fin e => (⟨2 * (i : ℕ) + 1, by have := i.isLt; omega⟩ : Fin (2 * e))) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have ht := t.isLt
      refine ⟨⟨(t : ℕ) / 2, by omega⟩, ?_⟩
      apply Fin.ext
      simp only
      omega
    · rintro ⟨i, rfl⟩
      simp only
      omega
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro i j h
    simp only [Fin.mk.injEq] at h
    apply Fin.ext
    omega

/-- The form with the size passed as an equation. -/
theorem card_odd_fin' (N e : ℕ) (h : N = 2 * e) :
    (Finset.univ.filter fun t : Fin N => (t : ℕ) % 2 = 1).card = e := by
  subst h
  exact card_odd_fin e

/-- `oddCls` is the set of odd classes in the form `% 2 = 1`. -/
theorem oddCls_eq (m : ℕ) :
    oddCls m = Finset.univ.filter (fun z : Fin (2 ^ m) => (z : ℕ) % 2 = 1) := by
  unfold oddCls
  exact Finset.filter_congr (fun z _ => Nat.odd_iff)

/-- `oddCls (d + 2)` has $2^{d+1}$ elements. -/
theorem oddCls_card (d : ℕ) : (oddCls (d + 2)).card = 2 ^ (d + 1) := by
  rw [oddCls_eq]
  exact card_odd_fin' (2 ^ (d + 2)) (2 ^ (d + 1)) (by ring)

/-- A proportion is at most 1. -/
theorem ratio_le_one (m : ℕ) (P : (Fin (2 ^ m) → Fin (2 ^ m)) → Prop) :
    (((ResSpace m).filter P).card : ℝ) / ((ResSpace m).card : ℝ) ≤ 1 := by
  have hpos : (0 : ℝ) < ((ResSpace m).card : ℝ) := by exact_mod_cast resSpace_card_pos m
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_filter_le _ _

/-- A proportion is at least 0. -/
theorem ratio_nonneg (m : ℕ) (P : (Fin (2 ^ m) → Fin (2 ^ m)) → Prop) :
    0 ≤ (((ResSpace m).filter P).card : ℝ) / ((ResSpace m).card : ℝ) := by
  positivity

/-- Rewriting a sum: $(\sum_z a_z/c)/N = (\sum_z a_z)/(Nc)$. -/
theorem sum_div_div {ι : Type} (O : Finset ι) (a : ι → ℝ) (c N : ℝ) :
    (∑ z ∈ O, a z / c) / N = (∑ z ∈ O, a z) / (N * c) := by
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

end UMAIN

open UMAIN

/-- **Theorem `Z41.z41B`** (`z41B_stmt`). -/
theorem z41B : z41B_stmt := by
  intro δ hδ
  refine (Filter.tendsto_add_atTop_iff_nat 2).1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (z41B_core δ hδ) tendsto_const_nhds (fun d => ?_)
    (fun d => ratio_le_one (d + 2) _)
  beta_reduce
  rw [← ratio_eq_prθ d _ (oddLocal_uniqueHSinkLarge d δ)]
  apply ratio_mono (d + 2)
  intro r hr hQ g hg hgr
  exact uniqueSinkLarge_of_gSinkLarge d g r hr hg hgr δ (gSinkLarge_of_uniqueHSinkLarge d _ δ hQ)

/-- **$\mu' \to 1$ of theorem `Z41.z41B`** (`z41B_mu_stmt`). -/
theorem z41B_mu : z41B_mu_stmt := by
  refine (Filter.tendsto_add_atTop_iff_nat 2).1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le muP_tendsto tendsto_const_nhds (fun d => ?_) (fun d => ?_)
  · beta_reduce
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
    have h2 : ((2 : ℝ) ^ (d + 2) / 2) = (2 : ℝ) ^ (d + 1) := by
      rw [pow_succ]
      ring
    have hterm : ∀ z ∈ oddCls (d + 2), prθ d (fun θ => ∀ v, Relation.ReflTransGen (GEdge d θ) v z) ≤
        (((ResSpace (d + 2)).filter fun r =>
            ∀ g : FMap (2 ^ (d + 2)), InT g → ResOf g r → ∀ v, Reach g v z).card : ℝ) /
          ((ResSpace (d + 2)).card : ℝ) := by
      intro z _
      rw [← ratio_eq_prθ d _ (oddLocal_ez d z)]
      apply ratio_mono (d + 2)
      intro r hr hQ g hg hgr v
      exact reach_of_gReach d g r hr hg hgr v z (hQ v)
    have hsum := Finset.sum_le_sum hterm
    unfold muP
    rw [← oddCls_eq, h2, ← sum_div_div]
    exact div_le_div_of_nonneg_right hsum h2pos.le
  · beta_reduce
    have h2 : ((2 : ℝ) ^ (d + 2) / 2) = (2 : ℝ) ^ (d + 1) := by
      rw [pow_succ]
      ring
    have hpos : (0 : ℝ) < ((ResSpace (d + 2)).card : ℝ) := by exact_mod_cast resSpace_card_pos _
    rw [h2, div_le_one (by positivity)]
    refine le_trans (Finset.sum_le_card_nsmul _ _ ((ResSpace (d + 2)).card : ℝ) (fun z _ => ?_)) ?_
    · exact_mod_cast Finset.card_filter_le _ _
    · rw [oddCls_card, nsmul_eq_mul]
      push_cast
      exact le_refl _

/-- **Theorem `Z41.z41C`** (`z41C_stmt`). -/
theorem z41C : z41C_stmt := by
  refine (Filter.tendsto_add_atTop_iff_nat 2).1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z41C_core
    (fun d => ratio_nonneg (d + 2) _) (fun d => ?_)
  beta_reduce
  have hloc : OddLocal d (fun θ => ¬ GINFSink d θ) := by
    intro θ θ' h
    exact not_congr (oddLocal_gINFSink d θ θ' h)
  rw [← ratio_eq_prθ d _ hloc]
  apply ratio_mono (d + 2)
  rintro r hr ⟨g, hg, hgr, hng⟩ hG
  exact hng (hasINFSink_of_gINFSink d g r hr hg hgr hG)

end Collatz.Buchi.R3.Z41
