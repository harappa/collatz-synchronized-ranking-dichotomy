/-
Implementation module `U_CAR` (the carry $D$ at a cut; steps 2 and 3 (1) of the written proof).
-/
import CollatzProof.Buchi.R3.F3.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.F3

open Collatz.Buchi Collatz.Buchi.R3.F22a

theorem two_T (y : ℕ) : 2 * T y = aT y * y + y % 2 := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · have : T y = y / 2 := by unfold T; rw [if_pos h]
    rw [this, aT, h]; omega
  · have : T y = (3 * y + 1) / 2 := by unfold T; rw [if_neg (by omega)]
    rw [this, aT, h]; omega

theorem cast_div_add_mod (y m : ℕ) : ((m : ℕ) : ℤ) * ((y / m : ℕ) : ℤ) + ((y % m : ℕ) : ℤ) = (y : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod y m)
  simpa only [Nat.cast_add, Nat.cast_mul] using h

/-- The identity of step 2 in the written proof: $k^iD^t_i = a_t(o_t \bmod k^i) + b_t - 2(o_{t+1} \bmod k^i)$. -/
theorem Dl_key (k i y : ℕ) :
    ((k ^ i : ℕ) : ℤ) * Dl k i y (T y) =
      (aT y : ℤ) * ((y % k ^ i : ℕ) : ℤ) + ((y % 2 : ℕ) : ℤ) - 2 * ((T y % k ^ i : ℕ) : ℤ) := by
  have ey := cast_div_add_mod y (k ^ i)
  have ez := cast_div_add_mod (T y) (k ^ i)
  have e2 : (2 : ℤ) * (T y : ℤ) = (aT y : ℤ) * (y : ℤ) + ((y % 2 : ℕ) : ℤ) := by
    have := congrArg (Nat.cast : ℕ → ℤ) (two_T y)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using this
  unfold Dl
  linear_combination (2 : ℤ) * ez - (aT y : ℤ) * ey + e2

/-- Step 2 in the written proof: $D^t_i \in \{-1, 0, 1, 2\}$. -/
theorem Dl_mem {k : ℕ} (hk : 2 ≤ k) (i y : ℕ) : Dl k i y (T y) ∈ Finset.Icc (-1 : ℤ) 2 := by
  have key := Dl_key k i y
  have hP : 0 < k ^ i := pow_pos (by omega : 0 < k) i
  have hym : y % k ^ i < k ^ i := Nat.mod_lt _ hP
  have hzm : T y % k ^ i < k ^ i := Nat.mod_lt _ hP
  have hb : y % 2 ≤ 1 := by omega
  have ha : aT y ≤ 3 := by unfold aT; omega
  have hP' : (0 : ℤ) < ((k ^ i : ℕ) : ℤ) := by exact_mod_cast hP
  have hym' : ((y % k ^ i : ℕ) : ℤ) + 1 ≤ ((k ^ i : ℕ) : ℤ) := by exact_mod_cast hym
  have hzm' : ((T y % k ^ i : ℕ) : ℤ) + 1 ≤ ((k ^ i : ℕ) : ℤ) := by exact_mod_cast hzm
  have hb' : ((y % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast hb
  have ha' : (aT y : ℤ) ≤ 3 := by exact_mod_cast ha
  have h0a : (0 : ℤ) ≤ (aT y : ℤ) := by positivity
  have h0y : (0 : ℤ) ≤ ((y % k ^ i : ℕ) : ℤ) := by positivity
  have h0z : (0 : ℤ) ≤ ((T y % k ^ i : ℕ) : ℤ) := by positivity
  have h0b : (0 : ℤ) ≤ ((y % 2 : ℕ) : ℤ) := by positivity
  rw [Finset.mem_Icc]
  constructor
  · by_contra hc
    push Not at hc
    have : Dl k i y (T y) ≤ -2 := by omega
    nlinarith
  · by_contra hc
    push Not at hc
    have : 3 ≤ Dl k i y (T y) := by omega
    nlinarith

/-- Step 3 (1) in the written proof: if $D^t_i = D^t_j$, cutting commutes with $T$ (no width condition and no $i \le j$ are needed). -/
theorem T_sp {k i j y : ℕ} (hk : 2 ≤ k) (h : Dl k i y (T y) = Dl k j y (T y)) :
    T (sp k i j y) = sp k i j (T y) := by
  have key := Dl_key k i y
  have e2 : (2 : ℤ) * (sp k i j (T y) : ℤ) = (aT y : ℤ) * (sp k i j y : ℤ) + ((y % 2 : ℕ) : ℤ) := by
    unfold sp
    simp only [Nat.cast_add, Nat.cast_mul]
    unfold Dl at h key
    linear_combination key - ((k ^ i : ℕ) : ℤ) * h
  have e3 : 2 * sp k i j (T y) = aT y * sp k i j y + y % 2 := by exact_mod_cast e2
  generalize sp k i j (T y) = z' at e3 ⊢
  generalize sp k i j y = y' at e3 ⊢
  rcases Nat.mod_two_eq_zero_or_one y with hb | hb
  · rw [aT, hb] at e3
    norm_num at e3
    unfold T; rw [if_pos (by omega)]; omega
  · rw [aT, hb] at e3
    norm_num at e3
    unfold T; rw [if_neg (by omega)]; omega

/-- Cutting an orbit: if $D^t_i = D^t_j$ for all $t < r$, then $T^t(\mathrm{sp}(x)) = \mathrm{sp}(T^t(x))$ for $t \le r$. -/
theorem iter_sp {k i j x r : ℕ} (hk : 2 ≤ k)
    (h : ∀ t, t < r → Dl k i (T^[t] x) (T (T^[t] x)) = Dl k j (T^[t] x) (T (T^[t] x))) :
    ∀ t, t ≤ r → T^[t] (sp k i j x) = sp k i j (T^[t] x) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    exact T_sp hk (h t (by omega))

end Collatz.Buchi.R3.F3
