/-
Implementation of module `U_CVX` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
Proves the declarations leaving no provisional proofs. Auxiliary lemmas are in the namespace `UCVX`.
Convex hulls and the linear functional `dotR`, separation (Hahn–Banach), convex combinations avoiding letters of frequency 0, images of
polytopes with rational vertices under linear maps with integer coefficients, and closedness of polytopes.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import Mathlib.Analysis.LocallyConvex.Separation
import CollatzProof.Buchi.R3.R5N.U_WORD

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UCVX

/-- Additivity of `dotR h` (the same content as `dotR_add`; kept as an auxiliary since it is needed before the lemmas below). -/
theorem dotR_add' {m : ℕ} (h x y : Fin m → ℝ) : dotR h (x + y) = dotR h x + dotR h y := by
  simp only [dotR, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Homogeneity of `dotR h`. -/
theorem dotR_smul' {m : ℕ} (h x : Fin m → ℝ) (c : ℝ) : dotR h (c • x) = c * dotR h x := by
  simp only [dotR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- `dotR h` is linear. -/
theorem isLinearMap_dotR {m : ℕ} (h : Fin m → ℝ) : IsLinearMap ℝ (dotR h) :=
  ⟨dotR_add' h, fun c x => by rw [dotR_smul', smul_eq_mul]⟩

/-- The coordinates of a frequency are nonnegative. -/
theorem wfreq_nonneg' {m : ℕ} (W : List (Fin m)) (s : Fin m) : 0 ≤ wfreq W s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- A continuous linear functional is the inner product with its values on the basis (on `Fin m → ℝ`). -/
theorem strongDual_eq_dotR {m : ℕ} (f : StrongDual ℝ (Fin m → ℝ)) (y : Fin m → ℝ) :
    f y = dotR (fun i => f (fun j => if i = j then 1 else 0)) y := by
  classical
  have h1 := LinearMap.pi_apply_eq_sum_univ (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) y
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h1
  rw [h1, dotR]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end UCVX

open UCVX

theorem dotR_le_of_mem_convexHull {m : ℕ} (h : Fin m → ℝ) (S : Set (Fin m → ℝ)) (c : ℝ)
    (hS : ∀ y ∈ S, dotR h y ≤ c) (x : Fin m → ℝ) (hx : x ∈ convexHull ℝ S) : dotR h x ≤ c := by
  have hsub : convexHull ℝ S ⊆ {w | dotR h w ≤ c} :=
    convexHull_min (fun y hy => hS y hy) (convex_halfSpace_le (isLinearMap_dotR h) c)
  exact hsub hx

/-- The value of a functional at a point of a convex hull is at most its value at some generator. -/
theorem exists_ge_of_mem_convexHull {m : ℕ} (h : Fin m → ℝ) (S : Set (Fin m → ℝ)) (x : Fin m → ℝ)
    (hx : x ∈ convexHull ℝ S) : ∃ y ∈ S, dotR h x ≤ dotR h y := by
  by_contra hne
  simp only [not_exists, not_and, not_le] at hne
  have hsub : convexHull ℝ S ⊆ {w | dotR h w < dotR h x} :=
    convexHull_min (fun y hy => hne y hy) (convex_halfSpace_lt (isLinearMap_dotR h) _)
  exact lt_irrefl _ (show dotR h x < dotR h x from hsub hx)

theorem continuous_dotR {m : ℕ} (h : Fin m → ℝ) : Continuous (dotR h) := by
  unfold dotR
  exact continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_apply s)

theorem dotR_add {m : ℕ} (h x y : Fin m → ℝ) : dotR h (x + y) = dotR h x + dotR h y :=
  dotR_add' h x y

theorem dotR_smul {m : ℕ} (h x : Fin m → ℝ) (c : ℝ) : dotR h (c • x) = c * dotR h x :=
  dotR_smul' h x c

/-- Separation (Hahn–Banach; Mathlib's `geometric_hahn_banach_point_closed` in the form of `dotR`). -/
theorem sep_dotR {m : ℕ} (C : Set (Fin m → ℝ)) (hC : Convex ℝ C) (hCl : IsClosed C) (x : Fin m → ℝ)
    (hx : x ∉ C) : ∃ h : Fin m → ℝ, ∀ y ∈ C, dotR h y < dotR h x := by
  obtain ⟨f, u, hfC, hux⟩ := geometric_hahn_banach_closed_point hC hCl hx
  refine ⟨fun i => f (fun j => if i = j then 1 else 0), fun y hy => ?_⟩
  rw [← strongDual_eq_dotR f y, ← strongDual_eq_dotR f x]
  exact (hfC y hy).trans hux

/-- A point where the frequencies of the letters of $T$ are 0 lies in the convex hull of the generators with no letter of $T$ (generator frequencies are nonnegative). -/
theorem mem_convexHull_avoid {m : ℕ} (S : Set (List (Fin m))) (hS : ∀ W ∈ S, W ≠ []) (x : Fin m → ℝ)
    (hx : x ∈ convexHull ℝ (wfreq '' S)) (T : Finset (Fin m)) (hT : ∀ s ∈ T, x s = 0) :
    x ∈ convexHull ℝ (wfreq '' {W | W ∈ S ∧ ∀ s ∈ T, s ∉ W}) := by
  classical
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hxz⟩ := mem_convexHull_iff_exists_fintype.mp hx
  -- Generators with positive weight contain no letter of $T$.
  have key : ∀ i, 0 < w i → z i ∈ wfreq '' {W | W ∈ S ∧ ∀ s ∈ T, s ∉ W} := by
    intro i hi
    obtain ⟨W, hWS, hWz⟩ := hz i
    refine ⟨W, ⟨hWS, fun s hs hsW => ?_⟩, hWz⟩
    have hxs : x s = ∑ j, w j * z j s := by
      rw [← hxz]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hnn : ∀ j, 0 ≤ w j * z j s := by
      intro j
      obtain ⟨V, _, hV⟩ := hz j
      rw [← hV]
      exact mul_nonneg (hw0 j) (wfreq_nonneg' V s)
    have hsum0 : ∑ j, w j * z j s = 0 := by rw [← hxs]; exact hT s hs
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hsum0 i
      (Finset.mem_univ i)
    have hzs : wfreq W s = 0 := by
      rw [hWz]
      rcases mul_eq_zero.mp hterm with h0 | h0
      · exact absurd h0 (ne_of_gt hi)
      · exact h0
    have hc : 0 < W.count s := List.count_pos_iff.mpr hsW
    have hl : 0 < W.length := List.length_pos_of_mem hsW
    have hc' : (0 : ℝ) < (W.count s : ℝ) := by exact_mod_cast hc
    have hl' : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast hl
    have : (0 : ℝ) < wfreq W s := div_pos hc' hl'
    exact absurd hzs (ne_of_gt this)
  -- Drop the indices of weight 0.
  set t : Finset ι := Finset.univ.filter (fun i => 0 < w i) with ht
  have hsum_t : ∑ i ∈ t, w i = 1 := by
    rw [ht, Finset.sum_filter_of_ne (fun i _ hi => lt_of_le_of_ne (hw0 i) (Ne.symm hi))]
    exact hw1
  have hx' : x = t.centerMass w z := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_t, ← hxz, ht, Finset.sum_filter_of_ne]
    intro i _ hi
    refine lt_of_le_of_ne (hw0 i) (fun h0 => hi ?_)
    rw [← h0, zero_smul]
  rw [hx']
  refine Finset.centerMass_mem_convexHull t (fun i _ => hw0 i) (by rw [hsum_t]; exact one_pos) ?_
  intro i hi
  exact key i (Finset.mem_filter.mp hi).2

/-- The image of a polytope with rational vertices under a linear map with integer coefficients is a polytope with rational vertices. -/
theorem ratPolytope_image_int {m : ℕ} (A : Fin m → ℕ → ℤ) (S : Set (Fin m → ℝ)) (hS : R5E.RatPolytope S) :
    R5E.RatPolytope ((fun x : Fin m → ℝ => fun i => ∑ s, x s * (A s i : ℝ)) '' S) := by
  classical
  obtain ⟨F, hF, rfl⟩ := hS
  let Φ : (Fin m → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun x i => ∑ s, x s * (A s i : ℝ)
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring }
  refine ⟨F.image Φ, ?_, ?_⟩
  · intro v hv i
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    choose q hq using hF y hy
    refine ⟨∑ s, q s * (A s i : ℚ), ?_⟩
    show ∑ s, y s * (A s i : ℝ) = ((∑ s, q s * (A s i : ℚ) : ℚ) : ℝ)
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hq s]
  · rw [Finset.coe_image]
    exact LinearMap.image_convexHull Φ (F : Set (Fin m → ℝ))

theorem isClosed_of_ratPolytope {ι : Type*} (S : Set (ι → ℝ)) (h : R5E.RatPolytope S) : IsClosed S := by
  obtain ⟨F, _, rfl⟩ := h
  exact (Set.Finite.isCompact_convexHull ℝ F.finite_toSet).isClosed

theorem isClosed_of_algPolytope {ι : Type*} (S : Set (ι → ℝ)) (h : IsAlgPolytope S) : IsClosed S := by
  obtain ⟨F, _, rfl⟩ := h
  exact (Set.Finite.isCompact_convexHull ℝ F.finite_toSet).isClosed

end Collatz.Buchi.R3.R5N
