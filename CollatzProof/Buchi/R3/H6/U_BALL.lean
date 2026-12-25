import CollatzProof.Buchi.R3.H6.Defs
import CollatzProof.Buchi.R3.H6.U_ES
import CollatzProof.Buchi.R3.H6.U_NC

/-!
# `R3/H6`, implementation `U_BALL`: the ball lemma

Proves `ball_K`, `ball_H`, `ball` without `sorry`.
Upstream: `U_ES.lean` (`pow_two_pow_eq`, `Es_cong`, `pow_two_pow_mul_cong`) and `U_NC.lean` (`choose_base`). The auxiliary lemmas are in
the namespace `Collatz.Buchi.R3.H6.UBALL`. The proof follows the written proof (part (K) by expansion, part (H) by induction on `m`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H6.UBALL

open Collatz.Buchi Collatz.Buchi.R3.H6 Matrix

/-- Additivity of the linear functional $M \mapsto \lambda^\top Mw$. -/
theorem fv_add (lam w : Fin 3 → ℤ) (M N : Matrix (Fin 3) (Fin 3) ℤ) :
    lam ⬝ᵥ ((M + N) *ᵥ w) = lam ⬝ᵥ (M *ᵥ w) + lam ⬝ᵥ (N *ᵥ w) := by
  rw [add_mulVec, dotProduct_add]

/-- Homogeneity of the linear functional $M \mapsto \lambda^\top Mw$. -/
theorem fv_smul (lam w : Fin 3 → ℤ) (c : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    lam ⬝ᵥ ((c • M) *ᵥ w) = c * lam ⬝ᵥ (M *ᵥ w) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The matrix identity of the expansion: $B(I + 2^{s+2}Z)(E_s + 2^{s+1}Z') = BE_s + 2^{s+1}(\cdots)$. -/
theorem expand (B Z Z' F : Matrix (Fin 3) (Fin 3) ℤ) (s : ℕ) :
    B * (1 + (2 ^ (s + 2) : ℤ) • Z) * (F + (2 ^ (s + 1) : ℤ) • Z') =
      B * F + (2 ^ (s + 1) : ℤ) • (B * Z' + (2 : ℤ) • (B * Z * F) + (2 ^ (s + 2) : ℤ) • (B * Z * Z')) := by
  simp only [mul_add, add_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_assoc]
  rw [show (2 : ℤ) ^ (s + 2) = 2 ^ (s + 1) * 2 by ring]
  abel

end Collatz.Buchi.R3.H6.UBALL

namespace Collatz.Buchi.R3.H6

open Collatz.Buchi Matrix

/-- Part (K) of the ball lemma: $\phi(y) = g(t_0 + 2^sy)$, $R = s + 2 + \rho$. -/
theorem ball_K (E : Matrix (Fin 3) (Fin 3) ℤ) (lam w : Fin 3 → ℤ) {t0 s ρ : ℕ} {b : ℤ}
    (hρ : ρ ≤ s) (hb : Odd b)
    (hx : lam ⬝ᵥ ((((1 + (4 : ℤ) • E) ^ t0) * Es E s) *ᵥ w) = 2 ^ ρ * b) (y j : ℕ) :
    ∃ u : ℤ, Odd u ∧
      gfam E lam w (t0 + 2 ^ s * (y + 2 ^ j)) - gfam E lam w (t0 + 2 ^ s * y) = 2 ^ (s + 2 + ρ + j) * u := by
  set A := (1 + (4 : ℤ) • E) with hA
  obtain ⟨Z, hZ⟩ := pow_two_pow_mul_cong E s y
  obtain ⟨Z', hZ'⟩ := Es_cong E s j
  set e := lam ⬝ᵥ ((A ^ t0 * Z' + (2 : ℤ) • (A ^ t0 * Z * Es E s) + (2 ^ (s + 2) : ℤ) • (A ^ t0 * Z * Z')) *ᵥ w)
  -- The difference is $2^{s+j+2}\lambda^\top A^{t_0}A^{2^sy}E_{s+j}w$
  have h1 : gfam E lam w (t0 + 2 ^ s * (y + 2 ^ j)) - gfam E lam w (t0 + 2 ^ s * y) =
      2 ^ (s + j + 2) * lam ⬝ᵥ ((A ^ t0 * A ^ (2 ^ s * y) * Es E (s + j)) *ᵥ w) := by
    show lam ⬝ᵥ (A ^ (t0 + 2 ^ s * (y + 2 ^ j)) *ᵥ w) - lam ⬝ᵥ (A ^ (t0 + 2 ^ s * y) *ᵥ w) = _
    rw [show t0 + 2 ^ s * (y + 2 ^ j) = t0 + 2 ^ s * y + 2 ^ (s + j) by ring, pow_add A (t0 + 2 ^ s * y),
      pow_two_pow_eq, mul_add, mul_one, UBALL.fv_add, mul_smul_comm, UBALL.fv_smul, pow_add A t0]
    ring
  -- $\lambda^\top A^{t_0}A^{2^sy}E_{s+j}w = 2^\rho b + 2^{s+1}e$
  have h2 : lam ⬝ᵥ ((A ^ t0 * A ^ (2 ^ s * y) * Es E (s + j)) *ᵥ w) = 2 ^ ρ * b + 2 ^ (s + 1) * e := by
    rw [hZ, hZ', UBALL.expand, UBALL.fv_add, UBALL.fv_smul, hx]
  refine ⟨b + 2 ^ (s + 1 - ρ) * e, ?_, ?_⟩
  · have hev : Even ((2 : ℤ) ^ (s + 1 - ρ) * e) :=
      (Int.even_pow.mpr ⟨even_two, by omega⟩).mul_right e
    exact hb.add_even hev
  · rw [h1, h2]
    have : (2 : ℤ) ^ (s + 1) = 2 ^ ρ * 2 ^ (s + 1 - ρ) := by rw [← pow_add]; congr 1; omega
    rw [this, show s + 2 + ρ + j = (s + j + 2) + ρ by ring, pow_add]
    ring

/-- Part (H) of the ball lemma. -/
theorem ball_H (E : Matrix (Fin 3) (Fin 3) ℤ) (lam w : Fin 3 → ℤ) {t0 s ρ : ℕ} {b : ℤ}
    (hρ : ρ ≤ s) (hb : Odd b)
    (hx : lam ⬝ᵥ ((((1 + (4 : ℤ) • E) ^ t0) * Es E s) *ᵥ w) = 2 ^ ρ * b) (m : ℕ) (c : ℤ)
    (hc : c ≡ gfam E lam w t0 [ZMOD 2 ^ (s + 2 + ρ)]) :
    ∃ y : ℕ, y < 2 ^ m ∧ gfam E lam w (t0 + 2 ^ s * y) ≡ c [ZMOD 2 ^ (s + 2 + ρ + m)] := by
  induction m with
  | zero => exact ⟨0, by norm_num, by simpa using hc.symm⟩
  | succ m ih =>
    obtain ⟨y, hy, hmod⟩ := ih
    obtain ⟨q, hq⟩ := Int.ModEq.dvd hmod
    rcases Int.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨y, by rw [pow_succ]; omega, Int.modEq_iff_dvd.mpr ⟨k, ?_⟩⟩
      rw [hq, hk, ← add_assoc, pow_succ]; ring
    · obtain ⟨u, ⟨l, hl⟩, hu⟩ := ball_K E lam w hρ hb hx y m
      refine ⟨y + 2 ^ m, by rw [pow_succ]; omega, Int.modEq_iff_dvd.mpr ⟨k - l, ?_⟩⟩
      have : c - gfam E lam w (t0 + 2 ^ s * (y + 2 ^ m)) =
          (c - gfam E lam w (t0 + 2 ^ s * y)) -
            (gfam E lam w (t0 + 2 ^ s * (y + 2 ^ m)) - gfam E lam w (t0 + 2 ^ s * y)) := by ring
      rw [this, hq, hu, hk, hl, ← add_assoc, pow_succ]; ring

/-- The ball lemma in the form used by the assembly (the choice of base point combined with part (H)). -/
theorem ball (E : Matrix (Fin 3) (Fin 3) ℤ) (lam w : Fin 3 → ℤ)
    (hnc : gfam E lam w 1 ≠ gfam E lam w 0) :
    ∃ t0 s R : ℕ, ∀ m : ℕ, ∀ c : ℤ, c ≡ gfam E lam w t0 [ZMOD 2 ^ R] →
      ∃ y : ℕ, gfam E lam w (t0 + 2 ^ s * y) ≡ c [ZMOD 2 ^ (R + m)] := by
  obtain ⟨t0, s, ρ, b, -, hρ, hb, hx⟩ := choose_base E lam w hnc
  refine ⟨t0, s, s + 2 + ρ, fun m c hc => ?_⟩
  obtain ⟨y, -, hy⟩ := ball_H E lam w hρ hb hx m c hc
  exact ⟨y, hy⟩

end Collatz.Buchi.R3.H6
