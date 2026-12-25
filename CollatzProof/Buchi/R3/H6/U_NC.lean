import CollatzProof.Buchi.R3.H6.Defs
import CollatzProof.Buchi.R3.H6.U_ES

/-!
# `R3/H6`, implementation `U_NC`: the finite form of the nonconstancy lemma and the choice of base point

Proves `nc_three` and `choose_base` without `sorry`.
Upstream: `U_ES.lean` (`Es_eq_aeval`, `ps_eq`, `Es_commute_pow`). The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H6.UNC`.
The proof follows the written proof: $p_sV = X - 2^{s+1}W_0$ ($V = \sum_{i \le s}(-2Xq_s)^i$), and by Cayley–Hamilton
$V(E) = r_0 + r_1E + r_2E^2$, $16E = E_s(\gamma_0 + \gamma_1A + \gamma_2A^2) + 2^{s+5}W(E)$.
(The written proof writes $-2^{s+5}W(E)$; here $W_0 := X(-Xq_s)^{s+1}$ absorbs the sign into $W$. The conclusion of the division is the same.)
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H6.UNC

open Collatz.Buchi Collatz.Buchi.R3.H6 Matrix Polynomial

/-- The polynomial step: $p_sV = X - 2^{s+1}W_0$. -/
theorem ps_mul_V (s : ℕ) :
    ps s * (∑ i ∈ Finset.range (s + 1), (C 2 * (-(X * qs s))) ^ i) =
      X - C (2 ^ (s + 1)) * (X * (-(X * qs s)) ^ (s + 1)) := by
  have hg := mul_neg_geom_sum (C 2 * (-(X * qs s)) : ℤ[X]) (s + 1)
  rw [ps_eq, C_pow]
  generalize (∑ i ∈ Finset.range (s + 1), (C 2 * (-(X * qs s))) ^ i) = V at hg ⊢
  rw [mul_pow] at hg
  generalize hY : -(X * qs s) = Y at hg ⊢
  have hXq : X * qs s = -Y := by rw [← hY, neg_neg]
  have : (X : ℤ[X]) * (1 + C 2 * X * qs s) = X * (1 - C 2 * Y) := by
    rw [mul_assoc (C 2), hXq]; ring
  rw [this]
  linear_combination X * hg

/-- The matrix step: $E_sV(E) = E - 2^{s+1}W(E)$. -/
theorem Es_mul_V (E : Matrix (Fin 3) (Fin 3) ℤ) (s : ℕ) :
    ∃ V W : ℤ[X], Es E s * aeval E V = E - (2 ^ (s + 1) : ℤ) • aeval E W := by
  refine ⟨∑ i ∈ Finset.range (s + 1), (C 2 * (-(X * qs s))) ^ i,
    X * (-(X * qs s)) ^ (s + 1), ?_⟩
  rw [Es_eq_aeval, ← map_mul, ps_mul_V, map_sub, map_mul, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]


/-- The Cayley–Hamilton step: every polynomial with integer coefficients, evaluated at $E$, is an integer combination of $1, E, E^2$. -/
theorem aeval_deg_two (E : Matrix (Fin 3) (Fin 3) ℤ) (V : ℤ[X]) :
    ∃ r0 r1 r2 : ℤ, aeval E V = r0 • (1 : Matrix (Fin 3) (Fin 3) ℤ) + r1 • E + r2 • E ^ 2 := by
  set r := V %ₘ E.charpoly with hr
  have h1 : aeval E r = aeval E V := aeval_modByMonic_eq_self_of_root (aeval_self_charpoly E)
  have hdeg : E.charpoly.natDegree = 3 := by
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hne : E.charpoly ≠ 1 := by
    intro h; rw [h, natDegree_one] at hdeg; exact absurd hdeg (by norm_num)
  have hlt : r.natDegree < 3 := hdeg ▸ natDegree_modByMonic_lt V (charpoly_monic E) hne
  refine ⟨r.coeff 0, r.coeff 1, r.coeff 2, ?_⟩
  have hsum := as_sum_range' r 3 hlt
  rw [← h1]
  conv_lhs => rw [hsum]
  simp [Finset.sum_range_succ, aeval_monomial, zsmul_eq_mul]

/-- $16(r_0 + r_1E + r_2E^2) = \gamma_0 + \gamma_1A + \gamma_2A^2$. -/
theorem sixteen_comb (E : Matrix (Fin 3) (Fin 3) ℤ) (r0 r1 r2 : ℤ) :
    (16 : ℤ) • (r0 • (1 : Matrix (Fin 3) (Fin 3) ℤ) + r1 • E + r2 • E ^ 2) =
      (16 * r0 - 4 * r1 + r2) • (1 + (4 : ℤ) • E) ^ 0 + (4 * r1 - 2 * r2) • (1 + (4 : ℤ) • E) ^ 1 +
        r2 • (1 + (4 : ℤ) • E) ^ 2 := by
  simp only [pow_zero, pow_one, sq, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  module


/-- The matrix identity of the nonconstancy lemma: $16E = E_s(\gamma_0 + \gamma_1A + \gamma_2A^2) + 2^{s+5}W$. -/
theorem sixteen_E (E : Matrix (Fin 3) (Fin 3) ℤ) (s : ℕ) :
    ∃ γ0 γ1 γ2 : ℤ, ∃ W : Matrix (Fin 3) (Fin 3) ℤ,
      (16 : ℤ) • E = Es E s * (γ0 • (1 + (4 : ℤ) • E) ^ 0 + γ1 • (1 + (4 : ℤ) • E) ^ 1 +
        γ2 • (1 + (4 : ℤ) • E) ^ 2) + (2 ^ (s + 5) : ℤ) • W := by
  obtain ⟨V, W, hVW⟩ := Es_mul_V E s
  obtain ⟨r0, r1, r2, hr⟩ := aeval_deg_two E V
  refine ⟨16 * r0 - 4 * r1 + r2, 4 * r1 - 2 * r2, r2, aeval E W, ?_⟩
  rw [← sixteen_comb, ← hr, mul_smul_comm, hVW]
  have : (2 ^ (s + 5) : ℤ) = 16 * 2 ^ (s + 1) := by ring
  rw [this, smul_sub, ← smul_smul]
  abel

/-- The linear functional $M \mapsto \lambda^\top Mw$. -/
theorem fv_add (lam w : Fin 3 → ℤ) (M N : Matrix (Fin 3) (Fin 3) ℤ) :
    lam ⬝ᵥ ((M + N) *ᵥ w) = lam ⬝ᵥ (M *ᵥ w) + lam ⬝ᵥ (N *ᵥ w) := by
  rw [add_mulVec, dotProduct_add]

theorem fv_smul (lam w : Fin 3 → ℤ) (c : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    lam ⬝ᵥ ((c • M) *ᵥ w) = c * lam ⬝ᵥ (M *ᵥ w) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

end Collatz.Buchi.R3.H6.UNC

namespace Collatz.Buchi.R3.H6

open Collatz.Buchi Matrix

/-- The nonconstancy lemma (finite form). $A = I + 4E$. -/
theorem nc_three (E : Matrix (Fin 3) (Fin 3) ℤ) (lam w : Fin 3 → ℤ) {s : ℕ} (hs : 3 ≤ s) (t : ℕ)
    (h : ∀ i, i < 3 → (2 ^ (s + 1) : ℤ) ∣ lam ⬝ᵥ ((((1 + (4 : ℤ) • E) ^ (t + i)) * Es E s) *ᵥ w)) :
    (2 ^ (s - 3) : ℤ) ∣ lam ⬝ᵥ ((((1 + (4 : ℤ) • E) ^ t) * E) *ᵥ w) := by
  obtain ⟨γ0, γ1, γ2, W, hW⟩ := UNC.sixteen_E E s
  set A := (1 + (4 : ℤ) • E) with hA
  have hc : ∀ i, A ^ t * (Es E s * A ^ i) = A ^ (t + i) * Es E s := by
    intro i; rw [(Es_commute_pow E s i).eq, ← mul_assoc, ← pow_add]
  have key : (16 : ℤ) * lam ⬝ᵥ ((A ^ t * E) *ᵥ w) =
      γ0 * lam ⬝ᵥ ((A ^ (t + 0) * Es E s) *ᵥ w) + γ1 * lam ⬝ᵥ ((A ^ (t + 1) * Es E s) *ᵥ w) +
        γ2 * lam ⬝ᵥ ((A ^ (t + 2) * Es E s) *ᵥ w) + 2 ^ (s + 5) * lam ⬝ᵥ ((A ^ t * W) *ᵥ w) := by
    rw [← UNC.fv_smul, ← mul_smul_comm, hW]
    simp only [mul_add, mul_smul_comm, hc, UNC.fv_add, UNC.fv_smul]
  have h16 : (2 ^ (s + 1) : ℤ) ∣ 16 * lam ⬝ᵥ ((A ^ t * E) *ᵥ w) := by
    rw [key]
    refine dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (h 0 (by norm_num)) _)
      (dvd_mul_of_dvd_right (h 1 (by norm_num)) _)) (dvd_mul_of_dvd_right (h 2 (by norm_num)) _))
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _)
  have he : (2 ^ (s + 1) : ℤ) = 2 ^ (s - 3) * 16 := by
    rw [show s + 1 = (s - 3) + 4 by omega, pow_add]; norm_num
  rw [he, mul_comm (16 : ℤ)] at h16
  exact Int.dvd_of_mul_dvd_mul_right (by norm_num) h16


/-- The choice of base point: if $g(1) \ne g(0)$, then there are $t_0 < 3$, $\rho \le s$, and an odd $b$ with
$\lambda^\top A^{t_0}E_sw = 2^\rho b$ (the written proof writes the valuation as $\rho$). -/
theorem choose_base (E : Matrix (Fin 3) (Fin 3) ℤ) (lam w : Fin 3 → ℤ)
    (hnc : gfam E lam w 1 ≠ gfam E lam w 0) :
    ∃ t0 s ρ : ℕ, ∃ b : ℤ, t0 < 3 ∧ ρ ≤ s ∧ Odd b ∧
      lam ⬝ᵥ ((((1 + (4 : ℤ) • E) ^ t0) * Es E s) *ᵥ w) = 2 ^ ρ * b := by
  set A := (1 + (4 : ℤ) • E) with hA
  -- $\delta := \lambda^\top Ew \ne 0$ ($g(1) - g(0) = 4\delta$)
  have hδ : lam ⬝ᵥ ((A ^ 0 * E) *ᵥ w) ≠ 0 := by
    intro h0
    apply hnc
    show lam ⬝ᵥ (A ^ 1 *ᵥ w) = lam ⬝ᵥ (A ^ 0 *ᵥ w)
    rw [pow_zero, one_mul] at h0
    rw [pow_one, pow_zero, hA, UNC.fv_add, UNC.fv_smul, h0, mul_zero, add_zero]
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hδ)
  -- $2^{s-3} = 2^{k+1} \nmid \delta$ ($s = k + 4$)
  have hnd : ¬ (2 ^ (k + 4 - 3) : ℤ) ∣ lam ⬝ᵥ ((A ^ 0 * E) *ᵥ w) := by
    intro hd
    rw [show k + 4 - 3 = k + 1 by omega, show (2 ^ (k + 1) : ℤ) = ((2 ^ (k + 1) : ℕ) : ℤ) by push_cast; rfl,
      Int.ofNat_dvd_left, hkm, pow_succ] at hd
    have h2 : 2 ∣ m := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h2)
  have hex : ∃ i, i < 3 ∧ ¬ (2 ^ (k + 4 + 1) : ℤ) ∣ lam ⬝ᵥ ((A ^ (0 + i) * Es E (k + 4)) *ᵥ w) := by
    by_contra hall
    push Not at hall
    exact hnd (nc_three E lam w (by omega) 0 hall)
  obtain ⟨i, hi, hndi⟩ := hex
  rw [zero_add] at hndi
  set x := lam ⬝ᵥ ((A ^ i * Es E (k + 4)) *ᵥ w) with hx
  have hx0 : x ≠ 0 := by rintro h; exact hndi (h ▸ dvd_zero _)
  obtain ⟨ρ, b', hb', hρb⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hx0)
  have hρ : ρ ≤ k + 4 := by
    by_contra hlt
    apply hndi
    rw [show (2 ^ (k + 4 + 1) : ℤ) = ((2 ^ (k + 4 + 1) : ℕ) : ℤ) by push_cast; rfl, Int.ofNat_dvd_left, hρb]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have hb'z : Odd (b' : ℤ) := by exact_mod_cast hb'
  rcases Int.natAbs_eq x with h | h
  · refine ⟨i, k + 4, ρ, b', hi, hρ, hb'z, ?_⟩
    rw [← hx, h, hρb]; push_cast; ring
  · refine ⟨i, k + 4, ρ, -b', hi, hρ, hb'z.neg, ?_⟩
    rw [← hx, h, hρb]; push_cast; ring

end Collatz.Buchi.R3.H6
