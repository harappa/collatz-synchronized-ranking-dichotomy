import CollatzProof.Buchi.R3.H6.Statements
import CollatzProof.Buchi.AutoWFOdd
import CollatzProof.Buchi.AutoWFAcc
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Shared definitions of `R3/H6` (no `sorry`)

All the implementation files `U_*.lean` import this file.
Existing components used (read only, unchanged): `Collatz.Buchi.T`, `padTo`, `pump_region`, `exists_three_pow_gt` (`LemmaB.lean`),
`Collatz.Buchi.AutoWF.T_iter_add`, `T_iter_mersenne_mul`, `le_two_pow_T_iter`, `rel_iter_chain` (`AutoWFOdd.lean`),
`Collatz.Buchi.AutoWFAccAux.gt_two_of_later`, `interH`, `interH_accepts` (`AutoWFAcc.lean`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H6

open Collatz.Buchi Matrix

/-! ## Validity and its 3-state automaton -/

/-- "Valid" in the written proof: every letter is 0 or 1, and no two adjacent letters are both 1. -/
def Valid (w : List ℕ) : Prop := (∀ d ∈ w, d ≤ 1) ∧ w.IsChain (fun a b => a + b ≤ 1)

/-- The transitions: state 0 (the previous letter is 0, or the start), 1 (the previous letter is 1), 2 (dead). -/
def vstep (q : Fin 3) (d : ℕ) : Fin 3 :=
  if q = 0 ∧ d = 0 then 0 else if q = 0 ∧ d = 1 then 1 else if q = 1 ∧ d = 0 then 0 else 2

/-- The automaton $\mathcal V$ of the written proof (reads only the left track of a pair word). -/
def VDFA : DFA (ℕ × ℕ) (Fin 3) where
  step q p := vstep q p.1
  start := 0
  accept := {0, 1}

/-- The product $\mathcal A' = \mathcal A \times \mathcal V$ of the written proof (the existing `interH`). The number of states is `Fintype.card τ * 3`. -/
abbrev prodV {τ : Type*} (N : DFA (ℕ × ℕ) τ) : DFA (ℕ × ℕ) (τ × Fin 3) :=
  AutoWFAccAux.interH N VDFA

/-! ## Transfer matrices -/

/-- The $S_d$ of the written proof: the state $(x, y, c) \mapsto (y, x + y, c + dy)$. -/
def Sd (d : ℕ) : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 1, 0; 0, (d : ℤ), 1]

/-- The $S_w = S_{w_{\ell-1}}\cdots S_{w_0}$ of the written proof (the matrix of the least significant letter on the right). -/
def Sw : List ℕ → Matrix (Fin 3) (Fin 3) ℤ
  | [] => 1
  | d :: w => Sw w * Sd d

/-- The $\sigma_0 = (1, 1, 0)^\top$ of the written proof. -/
def sigma0 : Fin 3 → ℤ := ![1, 1, 0]

/-! ## Quantities of the lemma on integer matrices -/

/-- The informal $E_s$ (a matrix recursion): $E_0 = E$, $E_{s+1} = E_s + 2^{s+1}E_s^2$; it agrees with the $p_s(E)$ of the written proof (the lemma `Es_eq_aeval`). -/
def Es (E : Matrix (Fin 3) (Fin 3) ℤ) : ℕ → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => E
  | s + 1 => Es E s + (2 ^ (s + 1) : ℤ) • (Es E s * Es E s)

open Polynomial in
/-- The $p_s$ of the written proof: $p_0 = X$, $p_{s+1} = p_s + 2^{s+1}p_s^2$ (integer coefficients). -/
noncomputable def ps : ℕ → ℤ[X]
  | 0 => X
  | s + 1 => ps s + C (2 ^ (s + 1)) * ps s ^ 2

open Polynomial in
/-- The $q_s$ of the written proof: $q_0 = 0$, $q_{s+1} = q_s + 2^s(1 + 2Xq_s)^2$. -/
noncomputable def qs : ℕ → ℤ[X]
  | 0 => 0
  | s + 1 => qs s + C (2 ^ s) * (1 + C 2 * X * qs s) ^ 2

/-- The family $g(t) = \lambda^\top A^tw$ ($A = I + 4E$). The $g$ of the written proof. -/
def gfam (E : Matrix (Fin 3) (Fin 3) ℤ) (lam w : Fin 3 → ℤ) (t : ℕ) : ℤ :=
  lam ⬝ᵥ (((1 + (4 : ℤ) • E) ^ t) *ᵥ w)

/-! ## Calibration -/

example : Sw [1, 0, 1] *ᵥ sigma0 = ![3, 5, 4] := by decide
example : (Sw [0, 1] * Sd 0) = Sw [0, 0, 1] := by decide
example : vstep (vstep (vstep 0 1) 0) 1 = 1 ∧ vstep (vstep 0 1) 1 = 2 := by decide
example (E : Matrix (Fin 3) (Fin 3) ℤ) : gfam E 0 0 5 = 0 := by simp [gfam]

end Collatz.Buchi.R3.H6
