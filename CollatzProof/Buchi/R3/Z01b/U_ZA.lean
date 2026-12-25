/-
An implementation of module `U_ZA`.
-/
import CollatzProof.Buchi.R3.Z01b.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

theorem ZAut.runFrom_append {α : Type u} {σ : Type v} (A : ZAut α σ) (s : σ) (a b : List α) :
    A.runFrom s (a ++ b) = A.runFrom (A.runFrom s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons c a ih => exact ih (A.step s c)

theorem ZAut.wsum_append {α : Type u} {σ : Type v} (A : ZAut α σ) (s : σ) (a b : List α) :
    A.wsum s (a ++ b) = A.wsum s a + A.wsum (A.runFrom s a) b := by
  induction a generalizing s with
  | nil => simp [ZAut.wsum, ZAut.runFrom]
  | cons c a ih =>
    simp only [List.cons_append, ZAut.wsum, ZAut.runFrom, ih]
    ring

/-- Repetition of a cycle: the state returns and the weight is multiplied by `k`. -/
theorem ZAut.rep_cycle {α : Type u} {σ : Type v} (A : ZAut α σ) (s : σ) (y : List α)
    (hy : A.runFrom s y = s) (k : ℕ) :
    A.runFrom s (List.flatten (List.replicate k y)) = s ∧
      A.wsum s (List.flatten (List.replicate k y)) = k * A.wsum s y := by
  induction k with
  | zero => simp [ZAut.runFrom, ZAut.wsum]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ZAut.runFrom_append, ZAut.wsum_append, hy, ih.1, ih.2]
    refine ⟨rfl, ?_⟩
    push_cast
    ring

namespace UZA

variable {α : Type u} {σ : Type v} (A : ZAut α σ)

/-- The weight of a pumped word. -/
lemma total_pump (s : σ) (x y z : List α) (hx : A.runFrom A.start x = s) (hy : A.runFrom s y = s)
    (k : ℕ) :
    A.runFrom A.start (x ++ List.flatten (List.replicate k y) ++ z) = A.runFrom s z ∧
    A.total (x ++ List.flatten (List.replicate k y) ++ z) =
      (A.wsum A.start x + A.wsum s z + A.fin (A.runFrom s z)) + k * A.wsum s y := by
  have hr := ZAut.rep_cycle A s y hy k
  have hrun : A.runFrom A.start (x ++ List.flatten (List.replicate k y) ++ z) = A.runFrom s z := by
    rw [ZAut.runFrom_append, ZAut.runFrom_append, hx, hr.1]
  refine ⟨hrun, ?_⟩
  unfold ZAut.total
  rw [hrun, ZAut.wsum_append, ZAut.wsum_append, ZAut.runFrom_append, hx, hr.1, hr.2]
  ring

lemma length_pump (x y z : List α) (k : ℕ) :
    (x ++ List.flatten (List.replicate k y) ++ z).length = x.length + k * y.length + z.length := by
  simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  omega

lemma pump_injective (x y z : List α) (hy : y ≠ []) (K : ℕ) :
    Function.Injective (fun k : ℕ => x ++ List.flatten (List.replicate (k + K) y) ++ z) := by
  intro k l h
  have := congrArg List.length h
  simp only [length_pump] at this
  have hpos : 0 < y.length := List.length_pos_iff.mpr hy
  have h2 : (k + K) * y.length = (l + K) * y.length := by omega
  have := Nat.eq_of_mul_eq_mul_right hpos h2
  omega

end UZA

open UZA in
/-- The ⇐ direction of lemma `Z01b.mp` (pumping; finiteness is not used). -/
theorem mp_mpr {α : Type u} {σ : Type v} (A : ZAut α σ) :
    ((∃ s y, A.Useful s ∧ y ≠ [] ∧ A.runFrom s y = s ∧ 0 < A.wsum s y) ∨
       ((∀ s y, A.Useful s → y ≠ [] → A.runFrom s y = s → A.wsum s y ≤ 0) ∧
        ∃ s y x z, A.Useful s ∧ y ≠ [] ∧ A.runFrom s y = s ∧ A.wsum s y = 0 ∧
          A.runFrom A.start x = s ∧ A.acc (A.runFrom s z) ∧
          0 < A.wsum A.start x + A.wsum s z + A.fin (A.runFrom s z))) → A.Pos.Infinite := by
  rintro (⟨s, y, ⟨⟨x, hx⟩, z, hz⟩, hy, hcyc, hpos⟩ | ⟨-, s, y, x, z, -, hy, hcyc, h0, hx, hz, hpos⟩)
  · set a := A.wsum A.start x + A.wsum s z + A.fin (A.runFrom s z) with ha
    refine Set.infinite_of_injective_forall_mem (pump_injective x y z hy (a.natAbs + 1)) (fun k => ?_)
    obtain ⟨hrun, htot⟩ := total_pump A s x y z hx hcyc (k + (a.natAbs + 1))
    show A.acc (A.runFrom A.start (x ++ List.flatten (List.replicate (k + (a.natAbs + 1)) y) ++ z)) ∧
      0 < A.total (x ++ List.flatten (List.replicate (k + (a.natAbs + 1)) y) ++ z)
    rw [hrun, htot]
    refine ⟨hz, ?_⟩
    have hb : (1 : ℤ) ≤ A.wsum s y := hpos
    have hK : ((k + (a.natAbs + 1) : ℕ) : ℤ) ≥ (a.natAbs : ℤ) + 1 := by push_cast; omega
    have hKb : ((k + (a.natAbs + 1) : ℕ) : ℤ) * A.wsum s y ≥ ((k + (a.natAbs + 1) : ℕ) : ℤ) := by
      have : (0 : ℤ) ≤ ((k + (a.natAbs + 1) : ℕ) : ℤ) := by positivity
      nlinarith
    have hA : -a ≤ (a.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs a
    linarith
  · refine Set.infinite_of_injective_forall_mem (pump_injective x y z hy 0) (fun k => ?_)
    obtain ⟨hrun, htot⟩ := total_pump A s x y z hx hcyc (k + 0)
    show A.acc (A.runFrom A.start (x ++ List.flatten (List.replicate (k + 0) y) ++ z)) ∧
      0 < A.total (x ++ List.flatten (List.replicate (k + 0) y) ++ z)
    rw [hrun, htot, h0]
    exact ⟨hz, by simpa using hpos⟩

end Collatz.Buchi.R3.Z01b
