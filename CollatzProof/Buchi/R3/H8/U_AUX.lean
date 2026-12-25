import CollatzProof.Buchi.R3.H8.Defs

/-!
# `R3/H8`, implementation `U_AUX`: arithmetic components of the assembly (steps 0, 6, 8 and items (a), (f))

The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H8.UAUX`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H8

open Collatz.Buchi

universe u

namespace UAUX

/-- `K 2^M ≤ 3^M` is closed upward in `M`. -/
lemma mono_three_two (K : ℕ) : ∀ M0 M, M0 ≤ M → K * 2 ^ M0 ≤ 3 ^ M0 → K * 2 ^ M ≤ 3 ^ M := by
  intro M0 M hle h
  induction M, hle using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    calc K * 2 ^ (n + 1) = 2 * (K * 2 ^ n) := by ring
      _ ≤ 2 * 3 ^ n := Nat.mul_le_mul_left 2 ih
      _ ≤ 3 * 3 ^ n := Nat.mul_le_mul_right _ (by norm_num)
      _ = 3 ^ (n + 1) := by ring

end UAUX

/-- Step 0: an even base is `2^e k'` (`e ≥ 1`, `k'` odd). -/
theorem even_split {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0) :
    ∃ e k', 1 ≤ e ∧ k = 2 ^ e * k' ∧ k' % 2 = 1 := by
  obtain ⟨e, k', hodd, hkk⟩ := Nat.exists_eq_two_pow_mul_odd (n := k) (by omega)
  have hk'1 : k' % 2 = 1 := Nat.odd_iff.mp hodd
  refine ⟨e, k', ?_, hkk, hk'1⟩
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    rw [pow_zero, one_mul] at hkk
    omega
  · exact he

/-- Step 6: if `e ≥ 1`, then for every `K` and `c` there is `m` with `c + 1 ≤ e m` and `K 2^M ≤ 3^M` (`M = e m - c`). -/
theorem exists_m (K c e : ℕ) (he : 1 ≤ e) :
    ∃ m, c + 1 ≤ e * m ∧ K * 2 ^ (e * m - c) ≤ 3 ^ (e * m - c) := by
  obtain ⟨M0, _, hM0⟩ := exists_three_pow_gt K
  have h0 : K * 2 ^ M0 ≤ 3 ^ M0 := by omega
  refine ⟨c + M0 + 1, ?_, ?_⟩
  · have : c + M0 + 1 ≤ e * (c + M0 + 1) := Nat.le_mul_of_pos_left _ he
    omega
  · have hge : c + M0 + 1 ≤ e * (c + M0 + 1) := Nat.le_mul_of_pos_left _ he
    exact UAUX.mono_three_two K M0 _ (by omega) h0

/-- Step 8: with `g := Nat.clog k N`, `N ≤ k^g < k N` (`N ≥ 1`). -/
theorem clog_bounds {k Nn : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ Nn) :
    Nn ≤ k ^ Nat.clog k Nn ∧ k ^ Nat.clog k Nn < k * Nn := by
  refine ⟨Nat.le_pow_clog (by omega) Nn, ?_⟩
  rcases Nat.eq_or_lt_of_le hN with h1 | h1
  · subst h1
    rw [Nat.clog_one_right, pow_zero, mul_one]
    omega
  · have hlt := Nat.pow_pred_clog_lt_self (b := k) (by omega) h1
    have hpos : 0 < Nat.clog k Nn := Nat.clog_pos (by omega) h1
    have hsucc : Nat.clog k Nn = (Nat.clog k Nn).pred + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
    rw [hsucc, pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)

/-- (For `b(s) < k^Bp` in item (a).) The value of a word with digits `< k` and length `≤ n` is `< k^n`. -/
theorem ofDigits_lt_pow {k : ℕ} (hk : 2 ≤ k) {w : List ℕ} (hw : ∀ d ∈ w, d < k) {n : ℕ}
    (hn : w.length ≤ n) : Nat.ofDigits k w < k ^ n :=
  lt_of_lt_of_le (Nat.ofDigits_lt_base_pow_length (by omega) hw)
    (Nat.pow_le_pow_right (by omega) hn)

/-- (For `2^t ≤ k^(a+m)` in item (f).) -/
theorem two_pow_t_le {k e k' : ℕ} (hkk : k = 2 ^ e * k') (hk' : 1 ≤ k') (a m c : ℕ) :
    2 ^ (e * a + (e * m - c)) ≤ k ^ (a + m) := by
  have h1 : 2 ^ (e * a + (e * m - c)) ≤ 2 ^ (e * (a + m)) :=
    Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_add]; omega)
  have h2 : 2 ^ (e * (a + m)) = (2 ^ e) ^ (a + m) := pow_mul 2 e (a + m)
  have h3 : 2 ^ e ≤ k := by
    rw [hkk]; exact Nat.le_mul_of_pos_right _ hk'
  calc 2 ^ (e * a + (e * m - c)) ≤ 2 ^ (e * (a + m)) := h1
    _ = (2 ^ e) ^ (a + m) := h2
    _ ≤ k ^ (a + m) := Nat.pow_le_pow_left h3 _

/-- (The cut-off in item (f).) If `x ≥ k^(a+m+L)`, `2^t ≤ k^(a+m)` and `B < k^L`, then `T^i x > B` (`i ≤ t`).
By the inequality (0) `n ≤ 2^i T^i n` (`AutoWF.le_two_pow_T_iter`). -/
theorem orbit_above {k x t a m L B : ℕ} (hx : k ^ (a + m + L) ≤ x) (ht : 2 ^ t ≤ k ^ (a + m))
    (hB : B < k ^ L) : ∀ i, i ≤ t → B < T^[i] x := by
  intro i hi
  have h0 := AutoWF.le_two_pow_T_iter i x
  have h2i : 2 ^ i ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hi
  have hpos : 0 < k ^ (a + m) := lt_of_lt_of_le (Nat.two_pow_pos t) ht
  have hle : k ^ (a + m) * k ^ L ≤ k ^ (a + m) * T^[i] x := by
    calc k ^ (a + m) * k ^ L = k ^ (a + m + L) := (pow_add k (a + m) L).symm
      _ ≤ x := hx
      _ ≤ 2 ^ i * T^[i] x := h0
      _ ≤ 2 ^ t * T^[i] x := Nat.mul_le_mul_right _ h2i
      _ ≤ k ^ (a + m) * T^[i] x := Nat.mul_le_mul_right _ ht
  have hL : k ^ L ≤ T^[i] x := Nat.le_of_mul_le_mul_left hle hpos
  omega

end Collatz.Buchi.R3.H8
