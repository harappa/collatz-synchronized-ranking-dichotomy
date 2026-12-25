/-
Implementation module `U_CMP` (growth and compression of the width; steps 1 and 4 of the written proof; a common part also used for `F8a.topband`).
-/
import CollatzProof.Buchi.R3.F3.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.F3

open Collatz.Buchi Collatz.Buchi.R3.F22a

theorem T_pos {y : ℕ} (hy : 0 < y) : 0 < T y := by
  unfold T; split_ifs with h <;> omega

theorem iter_pos {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < T^[t] x := by
  induction t with
  | zero => simpa using hx
  | succ t ih => rw [Function.iterate_succ_apply']; exact T_pos ih

theorem ell_T_le {k y : ℕ} (hk : 2 ≤ k) (hy : 0 < y) : ell k (T y) ≤ ell k y + 1 := by
  unfold ell
  rw [Nat.digits_length_le_iff (by omega)]
  have h1 := Nat.lt_base_pow_length_digits (b := k) (m := y) (by omega)
  have h2 : T y ≤ 2 * y := by unfold T; split_ifs <;> omega
  calc T y ≤ 2 * y := h2
    _ < 2 * k ^ (Nat.digits k y).length := by omega
    _ ≤ k * k ^ (Nat.digits k y).length := Nat.mul_le_mul_right _ hk
    _ = k ^ ((Nat.digits k y).length + 1) := by ring

theorem ell_le_T {k y : ℕ} (hk : 2 ≤ k) (hy : 0 < y) : ell k y ≤ ell k (T y) + 1 := by
  unfold ell
  rw [Nat.digits_length_le_iff (by omega)]
  have h1 := Nat.lt_base_pow_length_digits (b := k) (m := T y) (by omega)
  have h2 : y ≤ 2 * T y := by unfold T; split_ifs <;> omega
  calc y ≤ 2 * T y := h2
    _ < 2 * k ^ (Nat.digits k (T y)).length := by omega
    _ ≤ k * k ^ (Nat.digits k (T y)).length := Nat.mul_le_mul_right _ hk
    _ = k ^ ((Nat.digits k (T y)).length + 1) := by ring

theorem ell_iter_diff {k : ℕ} (hk : 2 ≤ k) {x : ℕ} (hx : 0 < x) (s d : ℕ) :
    ell k (T^[s + d] x) ≤ ell k (T^[s] x) + d ∧ ell k (T^[s] x) ≤ ell k (T^[s + d] x) + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hp := iter_pos hx (s + d)
    have e : T^[s + (d + 1)] x = T (T^[s + d] x) := by
      rw [show s + (d + 1) = (s + d) + 1 by omega, Function.iterate_succ_apply']
    rw [e]
    have h1 := ell_T_le hk hp
    have h2 := ell_le_T hk hp
    omega

/-- Step 1 in the written proof: over $r$ steps the widths along an orbit are within $r$ of each other. -/
theorem ell_orbit {k : ℕ} (hk : 2 ≤ k) {x : ℕ} (hx : 0 < x) {r s t : ℕ} (hs : s ≤ r) (ht : t ≤ r) :
    ell k (T^[s] x) ≤ ell k (T^[t] x) + r := by
  rcases le_total s t with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := (ell_iter_diff hk hx s d).2
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := (ell_iter_diff hk hx t d).1
    omega

/-- **A general form of step 4 in the written proof (compression)**. -/
theorem compress {k : ℕ} (hk : 2 ≤ k) {Q : ℕ → Prop} {r K L : ℕ} (hK : 1 ≤ K)
    (hstep : ∀ x, (∀ t, t ≤ r → K + L ≤ ell k (T^[t] x)) → Q x →
      ∃ x' J, Q x' ∧ 1 ≤ J ∧ J ≤ L ∧ ∀ t, t ≤ r → ell k (T^[t] x') + J = ell k (T^[t] x))
    {x0 : ℕ} (h0 : ∀ t, t ≤ r → K ≤ ell k (T^[t] x0)) (hQ0 : Q x0) :
    ∃ x, Q x ∧ ∀ t, t ≤ r → K ≤ ell k (T^[t] x) ∧ ell k (T^[t] x) ≤ K + r + L - 1 := by
  suffices H : ∀ m x, ell k x ≤ m → (∀ t, t ≤ r → K ≤ ell k (T^[t] x)) → Q x →
      ∃ x, Q x ∧ ∀ t, t ≤ r → K ≤ ell k (T^[t] x) ∧ ell k (T^[t] x) ≤ K + r + L - 1 from
    H _ x0 le_rfl h0 hQ0
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hxm hx hQ
    by_cases hmax : ∀ t, t ≤ r → ell k (T^[t] x) ≤ K + r + L - 1
    · exact ⟨x, hQ, fun t ht => ⟨hx t ht, hmax t ht⟩⟩
    · push Not at hmax
      obtain ⟨t0, ht0, hbig⟩ := hmax
      have hxpos : 0 < x := by
        have h := hx 0 (Nat.zero_le _)
        rcases Nat.eq_zero_or_pos x with h0 | h0
        · rw [h0] at h; simp [ell] at h; omega
        · exact h0
      have hmin : ∀ t, t ≤ r → K + L ≤ ell k (T^[t] x) := by
        intro t ht
        have := ell_orbit hk hxpos (r := r) ht0 ht
        omega
      obtain ⟨x', J, hQ', hJ1, hJL, hl⟩ := hstep x hmin hQ
      have hl0 := hl 0 (Nat.zero_le _)
      simp only [Function.iterate_zero, id] at hl0
      exact ih (ell k x') (by omega) x' le_rfl
        (fun t ht => by have := hl t ht; have := hmin t ht; omega) hQ'

end Collatz.Buchi.R3.F3
