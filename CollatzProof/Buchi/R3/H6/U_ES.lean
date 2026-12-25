import CollatzProof.Buchi.R3.H6.Defs

/-!
# `R3/H6`, implementation `U_ES`: properties of $E_s$

The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H6.UES`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H6

open Collatz.Buchi Matrix Polynomial

namespace UES

/-- The form $(1 + cX)^y = 1 + cZ$ is preserved by powers. -/
theorem one_add_smul_pow (c : ℤ) (X : Matrix (Fin 3) (Fin 3) ℤ) (y : ℕ) :
    ∃ Z : Matrix (Fin 3) (Fin 3) ℤ, (1 + c • X) ^ y = 1 + c • Z := by
  induction y with
  | zero => exact ⟨0, by simp⟩
  | succ y ih =>
    obtain ⟨Z, hZ⟩ := ih
    refine ⟨Z + X + c • (Z * X), ?_⟩
    rw [pow_succ, hZ]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_add, mul_smul_comm, smul_mul_assoc]
    abel

/-- `Es E s` commutes with `E`. -/
theorem Es_commute (E : Matrix (Fin 3) (Fin 3) ℤ) (s : ℕ) : Commute (Es E s) E := by
  induction s with
  | zero => exact Commute.refl E
  | succ s ih =>
    simp only [Es]
    exact ih.add_left ((ih.mul_left ih).smul_left _)

end UES

/-- Part (a) of the lemma on $E_s$ in the written proof. -/
theorem pow_two_pow_eq (E : Matrix (Fin 3) (Fin 3) ℤ) (s : ℕ) :
    (1 + (4 : ℤ) • E) ^ (2 ^ s) = 1 + (2 ^ (s + 2) : ℤ) • Es E s := by
  induction s with
  | zero => simp [Es]
  | succ s ih =>
    rw [pow_succ, pow_mul, ih, Es, sq]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul, smul_add, smul_smul]
    rw [show (2 : ℤ) ^ (s + 1 + 2) * 2 ^ (s + 1) = 2 ^ (s + 2) * 2 ^ (s + 2) by ring,
      show (2 : ℤ) ^ (s + 1 + 2) = 2 ^ (s + 2) + 2 ^ (s + 2) by ring, add_smul]
    abel

/-- Part (b) of the lemma on $E_s$ in the written proof. -/
theorem Es_cong (E : Matrix (Fin 3) (Fin 3) ℤ) (s j : ℕ) :
    ∃ Z : Matrix (Fin 3) (Fin 3) ℤ, Es E (s + j) = Es E s + (2 ^ (s + 1) : ℤ) • Z := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨Z, hZ⟩ := ih
    refine ⟨Z + (2 ^ j : ℤ) • (Es E (s + j) * Es E (s + j)), ?_⟩
    show Es E (s + j + 1) = _
    rw [Es, hZ, smul_add, smul_smul, ← pow_add,
      show s + 1 + j = s + j + 1 by omega, add_assoc]

/-- Part (c) of the lemma on $E_s$ in the written proof. -/
theorem pow_two_pow_mul_cong (E : Matrix (Fin 3) (Fin 3) ℤ) (s y : ℕ) :
    ∃ Z : Matrix (Fin 3) (Fin 3) ℤ, (1 + (4 : ℤ) • E) ^ (2 ^ s * y) = 1 + (2 ^ (s + 2) : ℤ) • Z := by
  rw [pow_mul, pow_two_pow_eq]
  exact UES.one_add_smul_pow _ _ y

/-- `Es` given by the matrix recursion is the $p_s(E)$ of the written proof. -/
theorem Es_eq_aeval (E : Matrix (Fin 3) (Fin 3) ℤ) (s : ℕ) : Es E s = aeval E (ps s) := by
  induction s with
  | zero => simp [Es, ps]
  | succ s ih =>
    simp only [Es, ps, map_add, map_mul, map_pow, ← ih, sq]
    rw [Algebra.smul_def, map_pow, aeval_C]

/-- Part (d) of the lemma on $E_s$ in the written proof. -/
theorem ps_eq (s : ℕ) : ps s = X * (1 + C 2 * X * qs s) := by
  induction s with
  | zero => simp [ps, qs]
  | succ s ih =>
    rw [ps, qs, ih]
    simp only [map_pow]
    ring

/-- `Es` commutes with the powers of $I + 4E$. -/
theorem Es_commute_pow (E : Matrix (Fin 3) (Fin 3) ℤ) (s t : ℕ) :
    Commute (Es E s) ((1 + (4 : ℤ) • E) ^ t) :=
  (((Commute.one_right _).add_right ((UES.Es_commute E s).smul_right _))).pow_right t

end Collatz.Buchi.R3.H6
