/-
Implementation of the module `U_CD` of `SRUp` and `SRUp.rho*_eq`.
The shared definitions are in `Defs.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Defs
import CollatzProof.Buchi.R3.SRUp.U_TR

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## U_CD -/

/-- Counting a range of values (general). -/
theorem card_range_le_of_factor {α β γ : Type} [Fintype α] [DecidableEq β] (f : α → β) (g : α → γ)
    (S : Finset γ) (hg : ∀ a, g a ∈ S) (hfg : ∀ a a', g a = g a' → f a = f a') :
    Fintype.card (Set.range f) ≤ S.card := by
  classical
  let φ : Set.range f → S := fun y => ⟨g y.2.choose, hg _⟩
  have hφ : Function.Injective φ := by
    intro y1 y2 h
    have h' : g y1.2.choose = g y2.2.choose := congrArg Subtype.val h
    apply Subtype.ext
    rw [← y1.2.choose_spec, ← y2.2.choose_spec]
    exact hfg _ _ h'
  have := Fintype.card_le_of_injective φ hφ
  simpa using this

theorem card_ProfT_le_pow (m : ℕ) (δ : ℝ) (D i : ℕ) : Fintype.card (ProfT m δ D i) ≤ 2 ^ i := by
  have := Fintype.card_range_le (fun u : Fin (2 ^ i) => prof m δ D i (u : ℕ))
  simpa using this

/-- There are at most $(i+1)^32^{m-i}$ profiles of layer $i$. -/
theorem card_ProfT_le_key (m : ℕ) (δ : ℝ) (D i : ℕ) (hi : i ≤ m) :
    Fintype.card (ProfT m δ D i) ≤ (i + 1) ^ 3 * 2 ^ (m - i) := by
  classical
  have hJ : ∀ u : ℕ, ∃ p : ℕ × ℕ, p.1 ≤ i ∧ p.2 ≤ i ∧
      preMax δ i u = (p.2 : ℝ) * Real.log 3 - (p.1 : ℝ) * Real.log 2 + δ * (p.1 : ℝ) := by
    intro u
    obtain ⟨J, a, h1, h2, h3⟩ := preMax_mem δ i u
    exact ⟨(J, a), h1, h2, h3⟩
  let key : Fin (2 ^ i) → (ℕ × ℕ) × ℕ × ℕ := fun u =>
    ((hJ u).choose, oddCnt u i, Collatz.Buchi.T^[i] u % 2 ^ (m - i))
  let S : Finset ((ℕ × ℕ) × ℕ × ℕ) :=
    (Finset.range (i + 1) ×ˢ Finset.range (i + 1)) ×ˢ (Finset.range (i + 1) ×ˢ Finset.range (2 ^ (m - i)))
  have hS : S.card = (i + 1) ^ 3 * 2 ^ (m - i) := by
    simp only [S, Finset.card_product, Finset.card_range]
    ring
  have hg : ∀ u, key u ∈ S := by
    intro u
    obtain ⟨h1, h2, -⟩ := (hJ u).choose_spec
    simp only [key, S, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by have := oddCnt_le (u : ℕ) i; omega, Nat.mod_lt _ (by positivity)⟩
  have hfg : ∀ u u', key u = key u' → prof m δ D i (u : ℕ) = prof m δ D i (u' : ℕ) := by
    intro u u' h
    simp only [key, Prod.mk.injEq] at h
    obtain ⟨hp, ho, hT⟩ := h
    apply prof_congr m δ D i hi _ _ _ ho hT
    rw [(hJ u).choose_spec.2.2, (hJ u').choose_spec.2.2, hp]
  have := card_range_le_of_factor (fun u : Fin (2 ^ i) => prof m δ D i (u : ℕ)) key S hg hfg
  rw [hS] at this
  exact this

namespace UCD

/-- $\#\{(J, a) \mid a \le J \le m\} = V$. -/
theorem card_tri (m : ℕ) :
    ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun q : ℕ × ℕ => q.2 ≤ q.1)).card = srV m := by
  unfold srV
  induction m with
  | zero => decide
  | succ k ih =>
    have hsplit : (Finset.range (k + 1 + 1) ×ˢ Finset.range (k + 1 + 1)).filter (fun q : ℕ × ℕ => q.2 ≤ q.1) =
        (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun q : ℕ × ℕ => q.2 ≤ q.1) ∪
          (Finset.range (k + 2)).image (fun a => (k + 1, a)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        by_cases hxk : x = k + 1
        · exact Or.inr ⟨y, by omega, hxk.symm, rfl⟩
        · exact Or.inl ⟨⟨by omega, by omega⟩, hxy⟩
      · rintro (⟨⟨hx, hy⟩, hxy⟩ | ⟨a, ha, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hxy⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun q : ℕ × ℕ => q.2 ≤ q.1))
        ((Finset.range (k + 2)).image (fun a => (k + 1, a))) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Prod.mk.injEq] at h2
      obtain ⟨a, -, hx, -⟩ := h2
      omega
    have hinj : Function.Injective (fun a : ℕ => (k + 1, a)) := by
      intro a b h
      simpa using h
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj, Finset.card_range, ih]
    have h2 : 2 ∣ (k + 1) * (k + 2) := by
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨(2 * t + 1) * (t + 1), by subst ht; ring⟩
      · exact ⟨(t + 1) * (2 * t + 3), by subst ht; ring⟩
    obtain ⟨c, hc⟩ := h2
    have e1 : (k + 1) * (k + 2) / 2 = c := by omega
    have e2 : (k + 1 + 1) * (k + 1 + 2) / 2 = c + (k + 2) := by
      have : (k + 1 + 1) * (k + 1 + 2) = 2 * (c + (k + 2)) := by nlinarith
      omega
    rw [e1, e2]

end UCD

/-- There are at most $V$ values of $\alpha$. -/
theorem card_AVT_le (m : ℕ) (δ : ℝ) (D : ℕ) : Fintype.card (AVT m δ D) ≤ srV m := by
  classical
  have hJ : ∀ r : ℕ, ∃ p : ℕ × ℕ, p.2 ≤ p.1 ∧ p.1 ≤ m ∧
      psiSR m δ r = (p.2 : ℝ) * Real.log 3 - (p.1 : ℝ) * Real.log 2 + δ * (p.1 : ℝ) := by
    intro r
    obtain ⟨J, a, h1, h2, h3⟩ := psiSR_mem m δ r
    exact ⟨(J, a), h1, h2, h3⟩
  let key : Fin (2 ^ m) → ℕ × ℕ := fun r => (hJ r).choose
  let S : Finset (ℕ × ℕ) := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun q => q.2 ≤ q.1)
  have hS : S.card = srV m := UCD.card_tri m
  have hg : ∀ r, key r ∈ S := by
    intro r
    obtain ⟨h1, h2, -⟩ := (hJ r).choose_spec
    simp only [key, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, h1⟩
  have hfg : ∀ r r', key r = key r' → alphaSR m δ D (r : ℕ) = alphaSR m δ D (r' : ℕ) := by
    intro r r' h
    simp only [alphaSR]
    rw [(hJ r).choose_spec.2.2, (hJ r').choose_spec.2.2]
    simp only [key] at h
    rw [h]
  have := card_range_le_of_factor (fun r : Fin (2 ^ m) => alphaSR m δ D (r : ℕ)) key S hg hfg
  rw [hS] at this
  exact this

theorem card_SRState_le (m : ℕ) (δ : ℝ) (D : ℕ) : Fintype.card (SRState m δ D) ≤ srBound m (srH m δ D) := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_prod]
  have hIcc : Fintype.card (Set.Icc (-(srH m δ D : ℤ)) (srH m δ D)) = 2 * srH m δ D + 1 := by
    have h := Int.card_fintype_Icc_of_le (a := -(srH m δ D : ℤ)) (b := (srH m δ D : ℤ)) (by omega)
    omega
  rw [hIcc]
  unfold srBound
  apply add_le_add
  · rw [← Fin.sum_univ_eq_sum_range (fun i => (min (2 ^ i) ((m + 1) ^ 3 * 2 ^ (m - i))) ^ 2)]
    apply Finset.sum_le_sum
    intro i _
    rw [Fintype.card_prod, ← sq]
    apply Nat.pow_le_pow_left
    apply le_min (card_ProfT_le_pow m δ D i)
    apply (card_ProfT_le_key m δ D i (le_of_lt i.2)).trans
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_left
    omega
  · have hA := card_AVT_le m δ D
    have h1 : Fintype.card (AVT m δ D) * Fintype.card (AVT m δ D) ≤ srV m ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hA hA
    calc Fintype.card (AVT m δ D) * Fintype.card (AVT m δ D) * (2 * srH m δ D + 1)
        ≤ srV m ^ 2 * (2 * srH m δ D + 1) := Nat.mul_le_mul_right _ h1
      _ ≤ srV m ^ 2 * (2 * srH m δ D + 2) := Nat.mul_le_mul_left _ (by omega)

theorem sr_bound_le : sr_bound_le_stmt := by
  intro m H
  unfold srBound srBoundCoarse
  apply Nat.add_le_add_right
  calc (∑ i ∈ Finset.range m, (min (2 ^ i) ((m + 1) ^ 3 * 2 ^ (m - i))) ^ 2)
      ≤ ∑ i ∈ Finset.range m, (m + 1) ^ 3 * 2 ^ m := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        calc (min (2 ^ i) ((m + 1) ^ 3 * 2 ^ (m - i))) ^ 2
            = min (2 ^ i) ((m + 1) ^ 3 * 2 ^ (m - i)) * min (2 ^ i) ((m + 1) ^ 3 * 2 ^ (m - i)) := sq _
          _ ≤ 2 ^ i * ((m + 1) ^ 3 * 2 ^ (m - i)) := Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
          _ = (m + 1) ^ 3 * 2 ^ m := by
            rw [show m = i + (m - i) by omega, pow_add]
            rw [show i + (m - i) - i = m - i by omega]
            ring
    _ = m * (m + 1) ^ 3 * 2 ^ m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

end Collatz.Buchi.R3.SRUp
