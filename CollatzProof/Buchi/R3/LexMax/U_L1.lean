/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_L1`: the arithmetic of κ and the order (LEXMAX 1, and
the premises of LEXMAX 2 and the coefficients of LEXMAX 4, in the written proof).
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UL1`. The lemmas of the upstream module `U_B1a` are not used
(the step of `oddCnt` and its dependence on residues are shown directly here).
-/
import CollatzProof.Buchi.R3.LexMax.U_B1a

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

namespace UL1

/-- The even branch of `T`. -/
theorem T_of_even (n : ℕ) (h : n % 2 = 0) : Collatz.Buchi.T n = n / 2 := by
  unfold Collatz.Buchi.T; simp [h]

/-- The odd branch of `T`. -/
theorem T_of_odd (n : ℕ) (h : n % 2 = 1) : Collatz.Buchi.T n = (3 * n + 1) / 2 := by
  unfold Collatz.Buchi.T; simp [h]

/-- One step of `oddCnt`: $a_{j+1} = a_j + [T^j x \text{ odd}]$. -/
theorem oddCnt_succ (x j : ℕ) :
    oddCnt x (j + 1) = oddCnt x j + (if Collatz.Buchi.T^[j] x % 2 = 1 then 1 else 0) := by
  unfold oddCnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem oddCnt_zero (x : ℕ) : oddCnt x 0 = 0 := by
  simp [oddCnt]

/-- The one-step estimate $2(T n + 1) \le 3(n + 1)$. -/
theorem T_step_bound (n : ℕ) : 2 * (Collatz.Buchi.T n + 1) ≤ 3 * (n + 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [T_of_even n h]; omega
  · rw [T_of_odd n h]; omega

/-- `T` after adding an even number: $T(w + 2K) = T(w) + 3K$ (`w` odd), $T(w) + K$ (even). -/
theorem T_add_two_mul (w K : ℕ) :
    Collatz.Buchi.T (w + 2 * K) = Collatz.Buchi.T w + (if w % 2 = 1 then 3 * K else K) := by
  have h2 : (w + 2 * K) % 2 = w % 2 := Nat.add_mul_mod_self_left w 2 K
  rcases Nat.mod_two_eq_zero_or_one w with hw | hw
  · rw [T_of_even _ (by omega), T_of_even _ hw]
    split_ifs <;> omega
  · rw [T_of_odd _ (by omega), T_of_odd _ hw]
    simp only [hw, ↓reduceIte]
    omega

/-- Transitivity of the comparison for $S_i \le S_j$ (`3^a * 2^j ≤ 3^b * 2^i`). -/
theorem S_trans_le {a b c i j k : ℕ} (h1 : 3 ^ a * 2 ^ j ≤ 3 ^ b * 2 ^ i)
    (h2 : 3 ^ b * 2 ^ k ≤ 3 ^ c * 2 ^ j) : 3 ^ a * 2 ^ k ≤ 3 ^ c * 2 ^ i := by
  have hpos : 0 < 3 ^ b * 2 ^ j := by positivity
  have h := Nat.mul_le_mul h1 h2
  have e1 : 3 ^ a * 2 ^ j * (3 ^ b * 2 ^ k) = (3 ^ b * 2 ^ j) * (3 ^ a * 2 ^ k) := by ring
  have e2 : 3 ^ b * 2 ^ i * (3 ^ c * 2 ^ j) = (3 ^ b * 2 ^ j) * (3 ^ c * 2 ^ i) := by ring
  rw [e1, e2] at h
  exact Nat.le_of_mul_le_mul_left h hpos

/-- If `3^A * 2^j = 3^B * 2^i`, then `i = j` (2-adic valuation). -/
theorem pow23_inj {A B i j : ℕ} (h : 3 ^ A * 2 ^ j = 3 ^ B * 2 ^ i) : i = j := by
  have odd3 : ∀ n : ℕ, (3 ^ n) % 2 = 1 := by
    intro n; rw [Nat.pow_mod]; norm_num
  have key : ∀ {A B i j : ℕ}, 3 ^ A * 2 ^ j = 3 ^ B * 2 ^ i → i < j → False := by
    intro A B i j h hij
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    have e : 3 ^ A * 2 ^ (i + (d + 1)) = 2 ^ i * (2 * (3 ^ A * 2 ^ d)) := by ring
    have e' : 3 ^ B * 2 ^ i = 2 ^ i * 3 ^ B := by ring
    rw [e, e'] at h
    have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
    have := odd3 B
    omega
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (key h hij).elim
  · exact hij
  · exact (key h.symm hij).elim

/-- One step of `jstar` (by definition). -/
theorem jstar_succ (x m : ℕ) :
    jstar x (m + 1) =
      if 3 ^ oddCnt x (jstar x m) * 2 ^ (m + 1) < 3 ^ oddCnt x (m + 1) * 2 ^ (jstar x m) then m + 1
      else jstar x m := rfl

/-- `jstar` is determined only by the values of `oddCnt` for `j ≤ m`. -/
theorem jstar_congr (x z : ℕ) :
    ∀ m, (∀ j, j ≤ m → oddCnt x j = oddCnt z j) → jstar x m = jstar z m
  | 0, _ => rfl
  | m + 1, h => by
    have ih := jstar_congr x z m (fun j hj => h j (by omega))
    have hle : jstar z m ≤ m := by
      clear ih h
      induction m with
      | zero => rfl
      | succ m ihm => rw [jstar_succ]; split_ifs <;> omega
    rw [jstar_succ, jstar_succ, ih, h (m + 1) le_rfl, h (jstar z m) (by omega)]

end UL1

theorem lexmax_order : lexmax_order_stmt := by
  intro m
  refine ⟨?_, ?_, ?_⟩
  · intro x y z h1 h2
    unfold lexRel at *
    omega
  · intro x h
    unfold lexRel at h
    omega
  · have e : lexRel m = InvImage (Prod.Lex (· < ·) (· < ·)) (key m) := by
      funext y x
      apply propext
      unfold lexRel InvImage
      rw [Prod.lex_def]
    rw [e]
    exact InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt)

theorem jstar_le (x m : ℕ) : jstar x m ≤ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [UL1.jstar_succ]; split_ifs <;> omega

theorem S_le_jstar (x m i : ℕ) (hi : i ≤ m) :
    3 ^ oddCnt x i * 2 ^ (jstar x m) ≤ 3 ^ oddCnt x (jstar x m) * 2 ^ i := by
  induction m generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ m ih =>
    rw [UL1.jstar_succ]
    split_ifs with h
    · rcases Nat.lt_or_ge i (m + 1) with hlt | hge
      · exact UL1.S_trans_le (ih i (by omega)) h.le
      · obtain rfl : i = m + 1 := by omega
        exact le_rfl
    · rcases Nat.lt_or_ge i (m + 1) with hlt | hge
      · exact ih i (by omega)
      · obtain rfl : i = m + 1 := by omega
        exact not_lt.mp h

theorem S_inj (x i j : ℕ) (h : 3 ^ oddCnt x i * 2 ^ j = 3 ^ oddCnt x j * 2 ^ i) : i = j :=
  UL1.pow23_inj h

theorem jstar_S_nonneg (x m : ℕ) : 2 ^ jstar x m ≤ 3 ^ oddCnt x (jstar x m) := by
  have h := S_le_jstar x m 0 (Nat.zero_le _)
  simpa [UL1.oddCnt_zero] using h

/-- Lifting (no upper bound on `r` is needed): if `j ≤ m`, then $T^j(r + 2^m y) = T^j(r) + 3^{a_j(r)}2^{m-j}y$. -/
theorem T_iter_lift (m r y j : ℕ) (hj : j ≤ m) :
    Collatz.Buchi.T^[j] (r + 2 ^ m * y) =
      Collatz.Buchi.T^[j] r + 3 ^ oddCnt r j * 2 ^ (m - j) * y := by
  induction j with
  | zero => simp [UL1.oddCnt_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      UL1.oddCnt_succ]
    obtain ⟨k, hk⟩ : ∃ k, m - j = k + 1 := ⟨m - j - 1, by omega⟩
    have hk' : m - (j + 1) = k := by omega
    rw [hk, hk']
    have e2 : 3 ^ oddCnt r j * 2 ^ (k + 1) * y = 2 * (3 ^ oddCnt r j * 2 ^ k * y) := by ring
    rw [e2, UL1.T_add_two_mul]
    split_ifs with hw
    · ring
    · ring

theorem T_iter_bound (r j : ℕ) : 2 ^ j * (Collatz.Buchi.T^[j] r + 1) ≤ 3 ^ j * (r + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h1 := UL1.T_step_bound (Collatz.Buchi.T^[j] r)
    calc 2 ^ (j + 1) * (Collatz.Buchi.T (Collatz.Buchi.T^[j] r) + 1)
        = 2 ^ j * (2 * (Collatz.Buchi.T (Collatz.Buchi.T^[j] r) + 1)) := by ring
      _ ≤ 2 ^ j * (3 * (Collatz.Buchi.T^[j] r + 1)) := Nat.mul_le_mul_left _ h1
      _ = 3 * (2 ^ j * (Collatz.Buchi.T^[j] r + 1)) := by ring
      _ ≤ 3 * (3 ^ j * (r + 1)) := Nat.mul_le_mul_left _ ih
      _ = 3 ^ (j + 1) * (r + 1) := by ring

namespace UL1

/-- If `i < m`, the parity of `T^i x` is determined by `x mod 2^m` alone (from `T_iter_lift`). -/
theorem parity_mod (x m i : ℕ) (hi : i < m) :
    Collatz.Buchi.T^[i] x % 2 = Collatz.Buchi.T^[i] (x % 2 ^ m) % 2 := by
  have hx : x = x % 2 ^ m + 2 ^ m * (x / 2 ^ m) := (Nat.mod_add_div x (2 ^ m)).symm
  conv_lhs => rw [hx]
  rw [T_iter_lift m (x % 2 ^ m) (x / 2 ^ m) i hi.le]
  obtain ⟨k, hk⟩ : ∃ k, m - i = k + 1 := ⟨m - i - 1, by omega⟩
  rw [hk]
  have e : 3 ^ oddCnt (x % 2 ^ m) i * 2 ^ (k + 1) * (x / 2 ^ m) =
      2 * (3 ^ oddCnt (x % 2 ^ m) i * 2 ^ k * (x / 2 ^ m)) := by ring
  rw [e, Nat.add_mul_mod_self_left]

/-- If `j ≤ m`, then `oddCnt x j = oddCnt (x % 2^m) j`. -/
theorem oddCnt_mod_le (x m j : ℕ) (hj : j ≤ m) : oddCnt x j = oddCnt (x % 2 ^ m) j := by
  unfold oddCnt
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  rw [parity_mod x m i (by omega)]

end UL1

theorem jstar_mod (x m : ℕ) : jstar x m = jstar (x % 2 ^ m) m :=
  UL1.jstar_congr x (x % 2 ^ m) m (fun j hj => UL1.oddCnt_mod_le x m j hj)

end Collatz.Buchi.R3.LexMax
