/-
Implementation of module `U_FAM` of `R3/Z03`.
Source: steps (1)–(4) of the proof of lemma `Z03.z03p_stmt` in the written proof. A simplified version (`K = k`, `j_i = i`):
admissibility follows since each factor is `-1` at `n = -1` (the `P` of step (3) of the written proof is not needed).
-/
import CollatzProof.Buchi.R3.Z03.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z03

open Collatz.Buchi

namespace UFAM

/-- Core: for `j₁ < j₂ ≤ k`, `3^{j₁} 2^{k-j₁} < 3^{j₂} 2^{k-j₂}`. -/
theorem coef_lt (k j₁ j₂ : ℕ) (h12 : j₁ < j₂) (h2 : j₂ ≤ k) :
    3 ^ j₁ * 2 ^ (k - j₁) < 3 ^ j₂ * 2 ^ (k - j₂) := by
  obtain ⟨d, rfl⟩ : ∃ d, j₂ = j₁ + d := ⟨j₂ - j₁, by omega⟩
  have hd : d ≠ 0 := by omega
  have hk : k - j₁ = (k - (j₁ + d)) + d := by omega
  rw [hk, pow_add, pow_add]
  have h23 : 2 ^ d < 3 ^ d := Nat.pow_lt_pow_left (by norm_num) hd
  have hpos : 0 < 3 ^ j₁ * 2 ^ (k - (j₁ + d)) := by positivity
  calc 3 ^ j₁ * (2 ^ (k - (j₁ + d)) * 2 ^ d)
      = (3 ^ j₁ * 2 ^ (k - (j₁ + d))) * 2 ^ d := by ring
    _ < (3 ^ j₁ * 2 ^ (k - (j₁ + d))) * 3 ^ d := Nat.mul_lt_mul_of_pos_left h23 hpos
    _ = 3 ^ j₁ * 3 ^ d * 2 ^ (k - (j₁ + d)) := by ring

/-- Closed form of the orbit: for `j ≤ k`, `T^j(2^k(μ+1) - 1) = 3^j 2^{k-j}(μ+1) - 1`. -/
theorem orbit_eq (k μ j : ℕ) (hj : j ≤ k) :
    T^[j] (2 ^ k * (μ + 1) - 1) = 3 ^ j * 2 ^ (k - j) * (μ + 1) - 1 :=
  Collatz.Buchi.AutoWF.T_iter_mersenne_mul k (μ + 1) (by omega) j hj

end UFAM

/-! ## The family of linear forms (simplified: `K = k`, `j_i = i`; the `P` of the written proof is not needed) -/

theorem famA_pos (k : ℕ) (i : Fin k) : 1 ≤ famA k i := by
  unfold famA
  have : 0 < 3 ^ (i : ℕ) * 2 ^ (k - i) := by positivity
  omega

theorem famB_pos (k : ℕ) (i : Fin k) : 1 ≤ famB k i := by
  unfold famB famA
  have hi := i.2
  have h2 : 2 ≤ 2 ^ (k - (i : ℕ)) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - (i : ℕ)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 1 ≤ 3 ^ (i : ℕ) := Nat.one_le_pow _ _ (by norm_num)
  have : 2 ≤ 3 ^ (i : ℕ) * 2 ^ (k - i) := by
    calc 2 = 1 * 2 := by norm_num
      _ ≤ 3 ^ (i : ℕ) * 2 ^ (k - i) := Nat.mul_le_mul h3 h2
  omega

theorem famA_strictMono (k : ℕ) : StrictMono (famA k) := by
  intro i j hij
  unfold famA
  exact UFAM.coef_lt k i j hij (le_of_lt j.2)

theorem fam_injective (k : ℕ) : Function.Injective (fun i => (famA k i, famB k i)) := by
  intro i j h
  exact (famA_strictMono k).injective (Prod.ext_iff.mp h).1

/-- Admissibility: at `n = -1`, `L_i(-1) = -1`, and the product is `±1`. -/
theorem fam_admissible (k : ℕ) : Admissible (famA k) (famB k) := by
  intro p _
  refine ⟨-1, ?_⟩
  have hfac : ∀ i : Fin k, ((famA k i : ℤ) * (-1) + (famB k i : ℤ)) = -1 := by
    intro i
    have h1 := famA_pos k i
    have hB : (famB k i : ℤ) = (famA k i : ℤ) - 1 := by
      unfold famB
      push_cast [h1]
      ring
    rw [hB]; ring
  rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_const]
  rw [Finset.card_univ, Fintype.card_fin]
  refine ⟨(-1) ^ k, 0, ?_⟩
  rw [← mul_pow]
  norm_num

/-- Correspondence with the orbit (step (1) of the written proof, `T_iter_mersenne_mul`): `L_i(μ) = T^i(2^k(μ+1) - 1)`. -/
theorem fam_orbit (k μ : ℕ) (i : Fin k) :
    famA k i * μ + famB k i = T^[(i : ℕ)] (2 ^ k * (μ + 1) - 1) := by
  rw [UFAM.orbit_eq k μ i (le_of_lt i.2)]
  have h1 := famA_pos k i
  unfold famB at *
  unfold famA at *
  set A := 3 ^ (i : ℕ) * 2 ^ (k - (i : ℕ)) with hA
  rw [Nat.mul_succ]
  omega

/-- The second half of step (1) of the written proof: for `j < k`, `T^j(z_μ)` is odd. -/
theorem orbit_odd (k μ j : ℕ) (hj : j < k) : T^[j] (2 ^ k * (μ + 1) - 1) % 2 = 1 := by
  rw [UFAM.orbit_eq k μ j (le_of_lt hj)]
  have hk : k - j = (k - j - 1) + 1 := by omega
  rw [hk, pow_succ]
  have hpos : 0 < 3 ^ j * 2 ^ (k - j - 1) * (μ + 1) := by positivity
  have he : 3 ^ j * (2 ^ (k - j - 1) * 2) * (μ + 1) = 2 * (3 ^ j * 2 ^ (k - j - 1) * (μ + 1)) := by
    ring
  rw [he]
  omega

/-- The second half of step (1) of the written proof: for `j₁ < j₂ ≤ k`, `T^{j₁}(z_μ) < T^{j₂}(z_μ)`. -/
theorem orbit_strictMono (k μ j₁ j₂ : ℕ) (h12 : j₁ < j₂) (h2 : j₂ ≤ k) :
    T^[j₁] (2 ^ k * (μ + 1) - 1) < T^[j₂] (2 ^ k * (μ + 1) - 1) := by
  rw [UFAM.orbit_eq k μ j₁ (by omega), UFAM.orbit_eq k μ j₂ h2]
  have hc := UFAM.coef_lt k j₁ j₂ h12 h2
  have hlt : 3 ^ j₁ * 2 ^ (k - j₁) * (μ + 1) < 3 ^ j₂ * 2 ^ (k - j₂) * (μ + 1) :=
    Nat.mul_lt_mul_of_pos_right hc (by omega)
  have hpos : 0 < 3 ^ j₁ * 2 ^ (k - j₁) * (μ + 1) := by positivity
  omega

/-- `p > μ` in step (4) of the written proof: `T^0(z_μ) = 2^k(μ+1) - 1 > μ` (`k ≥ 1`). -/
theorem orbit_gt (k μ : ℕ) (hk : 1 ≤ k) : μ < 2 ^ k * (μ + 1) - 1 := by
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have : 2 * (μ + 1) ≤ 2 ^ k * (μ + 1) := Nat.mul_le_mul_right _ h2
  omega

/-! ## Lemma `Z03.z03p_stmt` (step (4) of the written proof) -/

/-- Two indices `i₁ < i₂` from `2 ≤ #{i : …}`. -/
theorem two_le_card_filter {k : ℕ} (P : Fin k → Prop) [DecidablePred P]
    (h : 2 ≤ (Finset.univ.filter P).card) : ∃ i₁ i₂ : Fin k, i₁ < i₂ ∧ P i₁ ∧ P i₂ := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter P).card)
  rw [Finset.mem_filter] at ha hb
  rcases lt_or_gt_of_ne hab with h' | h'
  · exact ⟨a, b, h', ha.2, hb.2⟩
  · exact ⟨b, a, h', hb.2, ha.2⟩

theorem z03p_of_fixedTwo : MaynardFixedTwo 2 → z03p_stmt := by
  rintro ⟨k, hk⟩ B
  obtain ⟨n, hBn, hcnt⟩ := hk (famA k) (famB k) (famA_pos k) (famB_pos k) (fam_injective k)
    (fam_admissible k) B
  unfold primeCount at hcnt
  obtain ⟨i₁, i₂, h12, hp, hq⟩ := two_le_card_filter _ hcnt
  have hlt : (i₁ : ℕ) < i₂ := h12
  have hk1 : 1 ≤ k := by have := i₂.2; omega
  set z := 2 ^ k * (n + 1) - 1 with hz
  rw [fam_orbit k n i₁] at hp
  rw [fam_orbit k n i₂] at hq
  refine ⟨T^[(i₁ : ℕ)] z, T^[(i₂ : ℕ)] z, (i₂ : ℕ) - i₁, hp, hq, ?_, ?_, by omega, ?_, ?_⟩
  · -- `B < n < z ≤ T^{i₁} z`
    have hnz : n < z := orbit_gt k n hk1
    have hz1 : z ≤ T^[(i₁ : ℕ)] z := by
      rcases Nat.eq_zero_or_pos (i₁ : ℕ) with h0 | h0
      · rw [h0]; simp
      · have := orbit_strictMono k n 0 i₁ h0 (le_of_lt i₁.2)
        simp only [Function.iterate_zero, id_eq] at this
        exact le_of_lt this
    omega
  · exact orbit_strictMono k n i₁ i₂ hlt (le_of_lt i₂.2)
  · rw [← Function.iterate_add_apply]
    congr 1
    omega
  · intro i hi
    rw [← Function.iterate_add_apply]
    refine ⟨orbit_odd k n (i + i₁) (by have := i₂.2; omega), ?_⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0]; simp
    · exact le_of_lt (orbit_strictMono k n i₁ (i + i₁) (by omega) (by have := i₂.2; omega))

end Collatz.Buchi.R3.Z03
