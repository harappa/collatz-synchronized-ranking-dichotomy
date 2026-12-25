import CollatzProof.Buchi.R3.H6.Defs

/-!
# `R3/H6`, implementation `U_ORD`: the order modulo 4

The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H6.UORD`.
Route: from a left inverse to a right inverse (`Matrix.mul_eq_one_comm`); the reduction modulo 4 is an element of the finite group $M_3(\mathbb Z/4)^\times$;
with its order $L \ge 1$, $A^L \equiv I \pmod 4$; dividing the entries by 4 gives $E$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H6

open Collatz.Buchi Matrix

namespace UORD

/-- The ring homomorphism of reduction modulo 4. -/
abbrev red4 : Matrix (Fin 3) (Fin 3) ℤ →+* Matrix (Fin 3) (Fin 3) (ZMod 4) :=
  (Int.castRingHom (ZMod 4)).mapMatrix

end UORD

/-- A $3\times3$ integer matrix with an integer left inverse has a power of the form $I + 4E$. -/
theorem exists_pow_eq_one_add_four (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : ∃ M : Matrix (Fin 3) (Fin 3) ℤ, M * A = 1) :
    ∃ L : ℕ, ∃ E : Matrix (Fin 3) (Fin 3) ℤ, 1 ≤ L ∧ A ^ L = 1 + (4 : ℤ) • E := by
  obtain ⟨M, hMA⟩ := hA
  have hAM : A * M = 1 := mul_eq_one_comm.mp hMA
  let u : (Matrix (Fin 3) (Fin 3) (ZMod 4))ˣ :=
    ⟨UORD.red4 A, UORD.red4 M, by rw [← map_mul, hAM, map_one], by rw [← map_mul, hMA, map_one]⟩
  have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
  obtain ⟨L, hLpos, hL⟩ := hfin.exists_pow_eq_one
  have hred : UORD.red4 (A ^ L) = 1 := by
    have := congrArg Units.val hL
    simpa [u, map_pow] using this
  have hdvd : ∀ i j, (4 : ℤ) ∣ (A ^ L - 1) i j := by
    intro i j
    have h1 := congrFun (congrFun hred i) j
    have key := (ZMod.intCast_zmod_eq_zero_iff_dvd ((A ^ L - 1) i j) 4).mp
    simp only [Nat.cast_ofNat] at key
    apply key
    have h2 : ((A ^ L) i j : ZMod 4) = (1 : Matrix (Fin 3) (Fin 3) ℤ) i j := by
      simp only [UORD.red4, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] at h1
      rw [h1]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    simp [Matrix.sub_apply, h2]
  refine ⟨L, Matrix.of fun i j => (A ^ L - 1) i j / 4, hLpos, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' (hdvd i j), Matrix.sub_apply]
  ring

end Collatz.Buchi.R3.H6
