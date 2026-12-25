import CollatzProof.Buchi.R3.H6.Defs

/-!
# `R3/H6`, implementation `U_TM`: transfer matrices

The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H6.UTM`.
The lemmas of `U_ZW.lean` upstream are not used (the definitions of `zv` and `zvFrom` suffice).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H6

open Collatz.Buchi Matrix

namespace UTM

/-- The action of one letter: $(x, y, c) \mapsto (y, x + y, c + dy)$. -/
theorem Sd_mulVec (d : ℕ) (x y c : ℤ) : Sd d *ᵥ ![x, y, c] = ![y, x + y, c + (d : ℤ) * y] := by
  ext i
  fin_cases i <;> simp [Sd, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The first transfer-matrix identity for a general initial state: reading from position `k`. -/
theorem Sw_mulVec_fib (w : List ℕ) (k : ℕ) (c : ℤ) :
    Sw w *ᵥ ![(Nat.fib (k + 1) : ℤ), (Nat.fib (k + 2) : ℤ), c] =
      ![(Nat.fib (k + w.length + 1) : ℤ), (Nat.fib (k + w.length + 2) : ℤ), c + (zvFrom k w : ℤ)] := by
  induction w generalizing k c with
  | nil => simp [Sw, zvFrom]
  | cons d w ih =>
    rw [Sw, ← Matrix.mulVec_mulVec, Sd_mulVec]
    have hf : (Nat.fib (k + 1) : ℤ) + Nat.fib (k + 2) = Nat.fib (k + 1 + 2) := by
      rw [Nat.fib_add_two (n := k + 1)]
      push_cast; ring
    rw [hf, show k + 2 = k + 1 + 1 from rfl, ih (k + 1)]
    simp only [List.length_cons, zvFrom]
    have e1 : k + 1 + w.length + 1 = k + (w.length + 1) + 1 := by omega
    have e2 : k + 1 + w.length + 2 = k + (w.length + 1) + 2 := by omega
    rw [e1, e2]
    push_cast
    congr 1
    congr 1
    congr 1
    ring

/-- The inverse matrix of a single letter. -/
theorem Sd_left_inv (d : ℕ) : !![-1, 1, 0; 1, 0, 0; -(d : ℤ), 0, 1] * Sd d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Sd, Matrix.mul_apply, Fin.sum_univ_three]

end UTM

/-- The matrix of a concatenation is the product in reverse order: $S_{uv} = S_v S_u$. -/
theorem Sw_append (u v : List ℕ) : Sw (u ++ v) = Sw v * Sw u := by
  induction u with
  | nil => simp [Sw]
  | cons d u ih => rw [List.cons_append, Sw, Sw, ih, mul_assoc]

/-- The matrix of the $t$-fold repetition of a word $B$ is the $t$-th power: $S_{B^t} = (S_B)^t$. -/
theorem Sw_flatten_replicate (B : List ℕ) (t : ℕ) :
    Sw (List.flatten (List.replicate t B)) = Sw B ^ t := by
  induction t with
  | zero => simp [Sw]
  | succ t ih => rw [List.replicate_succ, List.flatten_cons, Sw_append, ih, pow_succ]

/-- The first transfer-matrix identity. -/
theorem Sw_sigma0 (w : List ℕ) :
    Sw w *ᵥ sigma0 = ![(Nat.fib (w.length + 1) : ℤ), (Nat.fib (w.length + 2) : ℤ), (zv w : ℤ)] := by
  have h := UTM.Sw_mulVec_fib w 0 0
  simp only [zero_add, Nat.fib_one, Nat.fib_two, Nat.cast_one] at h
  rw [sigma0, h, zv]

/-- The family form of the first transfer-matrix identity: $\mathrm{zv}(PB^tC) = \lambda^\top S_B^t w_0$, where $\lambda^\top$ is the third row of $S_C$
(index 2) and $w_0 = S_P\sigma_0$. -/
theorem zv_family (P B C : List ℕ) (t : ℕ) :
    ((zv (P ++ (List.flatten (List.replicate t B) ++ C)) : ℕ) : ℤ) =
      (Sw C 2) ⬝ᵥ ((Sw B ^ t) *ᵥ (Sw P *ᵥ sigma0)) := by
  have h := congrFun (Sw_sigma0 (P ++ (List.flatten (List.replicate t B) ++ C))) 2
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  rw [← h, Sw_append, Sw_append, Sw_flatten_replicate, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  rfl

/-- The second transfer-matrix fact: an integer left inverse. -/
theorem Sw_left_inv (w : List ℕ) : ∃ M : Matrix (Fin 3) (Fin 3) ℤ, M * Sw w = 1 := by
  induction w with
  | nil => exact ⟨1, by simp [Sw]⟩
  | cons d w ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨!![-1, 1, 0; 1, 0, 0; -(d : ℤ), 0, 1] * M, ?_⟩
    rw [Sw, show !![-1, 1, 0; 1, 0, 0; -(d : ℤ), 0, 1] * M * (Sw w * Sd d) =
        !![-1, 1, 0; 1, 0, 0; -(d : ℤ), 0, 1] * (M * Sw w) * Sd d by simp only [mul_assoc],
      hM, mul_one, UTM.Sd_left_inv]

end Collatz.Buchi.R3.H6
