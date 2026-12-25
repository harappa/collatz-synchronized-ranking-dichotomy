import CollatzProof.Buchi.R3.H2.Defs
import CollatzProof.Buchi.R3.H2.U_D1a

/-!
# Implementation of module `U_D1b`: steps 2 and 3 for Proposition `prop:pow2-mult`

`segment`. Upstream is `U_D1a` (`psi_orbit_pos`, `step1`).
Internal lemmas are in `Collatz.Buchi.R3.H2.UD1b`.

Difference from the paper (only in how the proof is written): the representative of the class `c` is taken to be $v = c + 2^K$,
and the constants are coarser than in the paper ($A_c = \sum_{i\le\sigma}2^{(\omega_i+1)^+}$, $B_c = \sum_{i\le\sigma}\psi^i(v)$,
$\Delta_c = 2\psi^{\sigma}(v)$; for $\sigma = \infty$, $A_c = 2Y$, $B_c = Y$). The maximum over the classes is
replaced by a sum. $\omega_\sigma = -1$ is not used; we use $(\omega_\sigma+1)^+ = 0$, from $\omega_\sigma < 0$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H2

open Collatz.Buchi Collatz.SyncDicho Collatz.Buchi.R3.F34

namespace UD1b

theorem omg_zero' (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ) (u : ℕ) : omg K e β u 0 = 0 := by
  unfold omg
  simp

/-- Read off an upper bound from the difference identity. -/
theorem bound_of (X b a u v A B : ℕ) (h : 2 * ((X : ℤ) - b) = (a : ℤ) * ((u : ℤ) - v))
    (ha : a ≤ A) (hb : b ≤ B) : X ≤ A * u + B := by
  have h1 : (a : ℤ) * u ≤ (A : ℤ) * u := by exact_mod_cast Nat.mul_le_mul_right u ha
  have h2 : (0 : ℤ) ≤ (a : ℤ) * v := by positivity
  have h3 : (b : ℤ) ≤ B := by exact_mod_cast hb
  have h4 : (0 : ℤ) ≤ (A : ℤ) * u := by positivity
  have : (X : ℤ) ≤ A * u + B := by linarith
  exact_mod_cast this

theorem pow_cast (m : ℕ) : (2 : ℤ) ^ m = ((2 ^ m : ℕ) : ℤ) := by push_cast; ring

/-- The constants for each class (with the class `c` fixed). -/
theorem per_class (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ) (hK : 1 ≤ K)
    (hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ psiZ K e β n)
    (hbdd : ∀ n : ℕ, 1 ≤ n → ∃ Y : ℕ, ∀ i : ℕ, (psiMap K e β)^[i] n ≤ Y) (c : ℕ) :
    ∃ A B Δ : ℕ, ∀ u : ℕ, 1 ≤ u → u % 2 ^ K = c →
      (∃ σ : ℕ, 1 ≤ σ ∧ (∀ i, i ≤ σ → (psiMap K e β)^[i] u ≤ A * u + B) ∧
          2 * (psiMap K e β)^[σ] u ≤ u + Δ) ∨
        (∀ i : ℕ, (psiMap K e β)^[i] u ≤ A * u + B) := by
  set f := psiMap K e β with hf
  by_cases hcK : c < 2 ^ K
  swap
  · refine ⟨0, 0, 0, fun u _ hu => ?_⟩
    exact absurd (hu ▸ Nat.mod_lt u (by positivity)) hcK
  set v := c + 2 ^ K with hvdef
  have hv : 1 ≤ v := by have : 1 ≤ 2 ^ K := Nat.one_le_two_pow; omega
  have hvc : v % 2 ^ K = c := by rw [hvdef, Nat.add_mod_right, Nat.mod_eq_of_lt hcK]
  by_cases hex : ∃ s, 1 ≤ s ∧ omg K e β v s < 0
  · -- Step 2: the first return σ
    classical
    set σ := Nat.find hex with hσdef
    obtain ⟨hσ1, hσneg⟩ := Nat.find_spec hex
    have hmin : ∀ i, i < σ → 0 ≤ omg K e β v i := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with h0 | hpos'
      · rw [h0, omg_zero']
      · have := Nat.find_min hex hi
        push Not at this
        exact this hpos'
    refine ⟨∑ i ∈ Finset.range (σ + 1), 2 ^ (omg K e β v i + 1).toNat,
      ∑ i ∈ Finset.range (σ + 1), f^[i] v, 2 * f^[σ] v, fun u hu huc => Or.inl ⟨σ, hσ1, ?_, ?_⟩⟩
    · intro i hi
      have hcu : v % 2 ^ K = u % 2 ^ K := by rw [hvc, huc]
      have h := (step1 K e β hK hpos v u σ hv hu hcu hmin i hi).2
      rw [pow_cast] at h
      refine bound_of _ _ _ u v _ _ h ?_ ?_
      · exact Finset.single_le_sum (f := fun i => 2 ^ (omg K e β v i + 1).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      · exact Finset.single_le_sum (f := fun i => f^[i] v)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    · have hcu : v % 2 ^ K = u % 2 ^ K := by rw [hvc, huc]
      have h := (step1 K e β hK hpos v u σ hv hu hcu hmin σ le_rfl).2
      have hσneg' : omg K e β v σ < 0 := hσneg
      have h0 : (omg K e β v σ + 1).toNat = 0 := by omega
      rw [h0, pow_zero, one_mul] at h
      have : (2 : ℤ) * ((f^[σ] u : ℕ) : ℤ) ≤ (u : ℤ) + 2 * ((f^[σ] v : ℕ) : ℤ) := by
        have : (0 : ℤ) ≤ (v : ℤ) := by positivity
        linarith
      exact_mod_cast this
  · -- Step 3: σ = ∞, boundedness at the two points v, v + 2^K
    push Not at hex
    have hall : ∀ i, 0 ≤ omg K e β v i := by
      intro i
      rcases Nat.eq_zero_or_pos i with h0 | hpos'
      · rw [h0, omg_zero']
      · exact hex i hpos'
    obtain ⟨Y1, hY1⟩ := hbdd v hv
    obtain ⟨Y2, hY2⟩ := hbdd (v + 2 ^ K) (by omega)
    refine ⟨2 * Y2, Y1, 0, fun u hu huc => Or.inr ?_⟩
    intro i
    have hmin : ∀ j, j < i → 0 ≤ omg K e β v j := fun j _ => hall j
    -- 2^{m_i} ≤ 2 Y2
    have hcv2 : v % 2 ^ K = (v + 2 ^ K) % 2 ^ K := (Nat.add_mod_right v (2 ^ K)).symm
    have h2 := (step1 K e β hK hpos v (v + 2 ^ K) i hv (by omega) hcv2 hmin i le_rfl).2
    rw [pow_cast] at h2
    have hA : 2 ^ (omg K e β v i + 1).toNat ≤ 2 * Y2 := by
      have hy2 : ((f^[i] (v + 2 ^ K) : ℕ) : ℤ) ≤ Y2 := by exact_mod_cast hY2 i
      have hy0 : (0 : ℤ) ≤ ((f^[i] v : ℕ) : ℤ) := by positivity
      have hk : (1 : ℤ) ≤ ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
      have ha0 : (0 : ℤ) ≤ ((2 ^ (omg K e β v i + 1).toNat : ℕ) : ℤ) := by positivity
      push_cast at h2
      have hsub : ((v : ℤ) + 2 ^ K) - v = 2 ^ K := by ring
      rw [hsub] at h2
      have : ((2 ^ (omg K e β v i + 1).toNat : ℕ) : ℤ) ≤ 2 * Y2 := by
        push_cast at hk ha0 ⊢
        nlinarith
      exact_mod_cast this
    have hcu : v % 2 ^ K = u % 2 ^ K := by rw [hvc, huc]
    have h := (step1 K e β hK hpos v u i hv hu hcu hmin i le_rfl).2
    rw [pow_cast] at h
    exact bound_of _ _ _ u v _ _ h hA (hY1 i)

end UD1b

open UD1b in
/-- **Steps 2 and 3**: with uniform `A B Δ`, for every positive integer `u`, either the orbit is bounded by $A u + B$ up to the first return `σ ≥ 1` and
$2\psi^{\sigma}(u) \le u + \Delta$, or the whole orbit is bounded by $A u + B$. -/
theorem segment (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ) (hK : 1 ≤ K) (hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ psiZ K e β n)
    (hbdd : ∀ n : ℕ, 1 ≤ n → ∃ Y : ℕ, ∀ i : ℕ, (psiMap K e β)^[i] n ≤ Y) :
    ∃ A B Δ : ℕ, ∀ u : ℕ, 1 ≤ u →
      (∃ σ : ℕ, 1 ≤ σ ∧ (∀ i, i ≤ σ → (psiMap K e β)^[i] u ≤ A * u + B) ∧
          2 * (psiMap K e β)^[σ] u ≤ u + Δ) ∨
        (∀ i : ℕ, (psiMap K e β)^[i] u ≤ A * u + B) := by
  have hc := per_class K e β hK hpos hbdd
  choose Af Bf Df hf using hc
  refine ⟨∑ c ∈ Finset.range (2 ^ K), Af c, ∑ c ∈ Finset.range (2 ^ K), Bf c,
    ∑ c ∈ Finset.range (2 ^ K), Df c, fun u hu => ?_⟩
  set c := u % 2 ^ K with hcdef
  have hmem : c ∈ Finset.range (2 ^ K) := Finset.mem_range.2 (Nat.mod_lt u (by positivity))
  have hA : Af c ≤ ∑ c ∈ Finset.range (2 ^ K), Af c :=
    Finset.single_le_sum (f := Af) (fun _ _ => Nat.zero_le _) hmem
  have hB : Bf c ≤ ∑ c ∈ Finset.range (2 ^ K), Bf c :=
    Finset.single_le_sum (f := Bf) (fun _ _ => Nat.zero_le _) hmem
  have hD : Df c ≤ ∑ c ∈ Finset.range (2 ^ K), Df c :=
    Finset.single_le_sum (f := Df) (fun _ _ => Nat.zero_le _) hmem
  have hmono : ∀ x, x ≤ Af c * u + Bf c →
      x ≤ (∑ c ∈ Finset.range (2 ^ K), Af c) * u + ∑ c ∈ Finset.range (2 ^ K), Bf c := by
    intro x hx
    have := Nat.mul_le_mul_right u hA
    omega
  rcases hf c u hu rfl with ⟨σ, hσ1, hb, hΔ⟩ | hall
  · exact Or.inl ⟨σ, hσ1, fun i hi => hmono _ (hb i hi), by omega⟩
  · exact Or.inr fun i => hmono _ (hall i)

end Collatz.Buchi.R3.H2
