/-
The module `U_SELF` of `R3/Z50` (part of the proof of `Z50.claimA_stmt` and `Z50.claimB_stmt`).
It builds on the modules imported below.
-/
import CollatzProof.Buchi.R3.Z50.Statements
import CollatzProof.Buchi.R3.Z50.Defs
import CollatzProof.Buchi.R3.Z50.U_BASEW
import CollatzProof.Buchi.R3.Z50.U_PUMP

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z50

open Collatz.Buchi
open Filter Topology

/-- Chain $i$ steps of descent at every step (transitivity). Only that the intermediate points `T^[j] x` (`j < i`) are above `N0` is used. -/
theorem rel_iterate {α : Type} (f : ℕ → α) (R : α → α → Prop) (htrans : ∀ x y z, R x y → R y z → R x z)
    (N0 : ℕ) (hdesc : ∀ n, N0 < n → R (f (T n)) (f n)) (x i : ℕ) (hi : 1 ≤ i)
    (hpts : ∀ j, j < i → N0 < T^[j] x) : R (f (T^[i] x)) (f x) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simpa using hdesc x (by simpa using hpts 0 (by omega))
    · have h1 := ih hpos (fun j hj => hpts j (by omega))
      have h2 := hdesc (T^[i] x) (hpts i (by omega))
      rw [← Function.iterate_succ_apply' T i x] at h2
      exact htrans _ _ _ h2 h1

/-- A cycle joining two orbits by agreement of classes (a self-loop if `t = 0`) is incompatible with a transitive irreflexive descent at every step. -/
theorem no_desc_of_cycle {α : Type} (f : ℕ → α) (R : α → α → Prop) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hirr : ∀ x, ¬ R x x) (N0 : ℕ) (hdesc : ∀ n, N0 < n → R (f (T n)) (f n)) (x y i t : ℕ) (hi : 1 ≤ i)
    (hfy : f (T^[i] x) = f y) (hty : T^[t] y = x) (hx : ∀ j, j < i → N0 < T^[j] x)
    (hy : ∀ j, j < t → N0 < T^[j] y) : False := by
  have h1 := rel_iterate f R htrans N0 hdesc x i hi hx
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    simp only [Function.iterate_zero, id_eq] at hty
    subst hty
    rw [hfy] at h1
    exact hirr _ h1
  · have h2 := rel_iterate f R htrans N0 hdesc y t ht hy
    rw [hty, ← hfy] at h2
    exact hirr _ (htrans _ _ _ h1 h2)

/-- Above every $N_0$ there is a cycle of classes of $c_b$. -/
def HasCycles (b : ℕ) : Prop :=
  ∀ N0 : ℕ, ∃ x y i t : ℕ, 1 ≤ i ∧ cnt b (T^[i] x) = cnt b y ∧ T^[t] y = x ∧
    (∀ j, j < i → N0 < T^[j] x) ∧ (∀ j, j < t → N0 < T^[j] y)

/-- If there is a cycle of classes above every $N_0$, the case $b$ of `Z50.claimA_stmt` holds (`no_desc_of_cycle` with `f := cnt b`). -/
theorem claimA_of_cycles (b : ℕ) (h : HasCycles b) :
    ∀ R : ((Fin b → Bool) → ℕ) → ((Fin b → Bool) → ℕ) → Prop,
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n → R (cnt b (T n)) (cnt b n) := by
  intro R htrans hirr ⟨N0, hdesc⟩
  obtain ⟨x, y, i, t, hi, hfy, hty, hx, hy⟩ := h N0
  exact no_desc_of_cycle (cnt b) R htrans hirr N0 hdesc x y i t hi hfy hty hx hy

/-- $L = k + 6$: $n_L = 2^{L-1} + 5$, $T(n_L) = 3\cdot2^{L-2} + 8$. -/
theorem T_self1 (k : ℕ) : T (2 ^ (k + 5) + 5) = 3 * 2 ^ (k + 4) + 8 := by
  unfold T
  rw [show k + 5 = (k + 4) + 1 by ring, pow_succ]
  have : 1 ≤ 2 ^ (k + 4) := Nat.one_le_two_pow
  split_ifs with h <;> omega

/-- $\mathrm{bin}(2^{k+5} + 5) = 1\,0^{k+2}\,101$. -/
theorem wd_self1 (k : ℕ) :
    wd (2 ^ (k + 5) + 5) = [true] ++ List.replicate (k + 2) false ++ [true, false, true] := by
  have hx : 2 ^ (k + 5) + 5 = 2 * (2 * (2 * (1 * 2 ^ (k + 2)) + 1)) + 1 := by
    rw [show k + 5 = (k + 2) + 3 by ring, pow_add]; ring
  rw [hx, wd_two_mul_add_one, wd_two_mul _ (by omega), wd_two_mul_add_one, wd_shift_zero 1 one_ne_zero, wd_one]
  simp

/-- $\mathrm{bin}(3\cdot 2^{k+4} + 8) = 11\,0^{k}\,1000$. -/
theorem wd_self1T (k : ℕ) :
    wd (3 * 2 ^ (k + 4) + 8) = [true, true] ++ List.replicate k false ++ [true, false, false, false] := by
  have hx : 3 * 2 ^ (k + 4) + 8 = (2 * (3 * 2 ^ k) + 1) * 2 ^ 3 := by
    rw [show k + 4 = k + 1 + 3 by ring, pow_add, pow_succ]; ring
  have h3 : wd 3 = [true, true] := by decide
  rw [hx, wd_shift_zero _ (by omega), wd_two_mul_add_one, wd_shift_zero 3 (by norm_num), h3]
  simp

/-- The self-loop for $b = 1$: $c_1(T n_L) = c_1(n_L)$ ($k + 4$ zeros and 3 ones). -/
theorem cnt_self1 (k : ℕ) : cnt 1 (T (2 ^ (k + 5) + 5)) = cnt 1 (2 ^ (k + 5) + 5) := by
  rw [T_self1]
  apply cnt_eq_of_perm
  rw [wd_self1T, wd_self1]
  have h := perm_pump_both 1 le_rfl [true, true] [true, false, false, false] [true] [true, false, true] false 0 2
    (by norm_num) (by norm_num) (by decide) k
  simpa [Nat.add_comm] using h

/-- $L = k + 8$: $n_L = 2^{L-1} + 11$, $T(n_L) = 3\cdot2^{L-2} + 17$. -/
theorem T_self2 (k : ℕ) : T (2 ^ (k + 7) + 11) = 3 * 2 ^ (k + 6) + 17 := by
  unfold T
  rw [show k + 7 = (k + 6) + 1 by ring, pow_succ]
  have : 1 ≤ 2 ^ (k + 6) := Nat.one_le_two_pow
  split_ifs with h <;> omega

/-- $\mathrm{bin}(2^{k+7} + 11) = 1\,0^{k+3}\,1011$. -/
theorem wd_self2 (k : ℕ) :
    wd (2 ^ (k + 7) + 11) = [true] ++ List.replicate (k + 3) false ++ [true, false, true, true] := by
  have hx : 2 ^ (k + 7) + 11 = 2 * (2 * (2 * (2 * (1 * 2 ^ (k + 3)) + 1)) + 1) + 1 := by
    rw [show k + 7 = (k + 3) + 4 by ring, pow_add]; ring
  rw [hx, wd_two_mul_add_one, wd_two_mul_add_one, wd_two_mul _ (by omega), wd_two_mul_add_one,
    wd_shift_zero 1 one_ne_zero, wd_one]
  simp

/-- $\mathrm{bin}(3\cdot 2^{k+6} + 17) = 11\,0^{k+1}\,10001$. -/
theorem wd_self2T (k : ℕ) :
    wd (3 * 2 ^ (k + 6) + 17) = [true, true] ++ List.replicate (k + 1) false ++ [true, false, false, false, true] := by
  have hx : 3 * 2 ^ (k + 6) + 17 = 2 * (2 * (2 * (2 * (2 * (3 * 2 ^ (k + 1)) + 1)))) + 1 := by
    rw [show k + 6 = (k + 1) + 5 by ring, pow_add]; ring
  have h3 : wd 3 = [true, true] := by decide
  have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  rw [hx, wd_two_mul_add_one, wd_two_mul _ (by omega), wd_two_mul _ (by omega), wd_two_mul _ (by omega),
    wd_two_mul_add_one, wd_shift_zero 3 (by norm_num), h3]
  simp

/-- The self-loop for $b = 2$: $c_2(T n_L) = c_2(n_L)$ ($00{:}k+4$, $01{:}2$, $10{:}2$, $11{:}1$). -/
theorem cnt_self2 (k : ℕ) : cnt 2 (T (2 ^ (k + 7) + 11)) = cnt 2 (2 ^ (k + 7) + 11) := by
  rw [T_self2]
  apply cnt_eq_of_perm
  rw [wd_self2T, wd_self2]
  have h := perm_pump_both 2 (by norm_num) [true, true] [true, false, false, false, true] [true] [true, false, true, true]
    false 1 3 (by norm_num) (by norm_num) (by decide) k
  simpa [Nat.add_comm] using h

/-- $b = 1$: by the self-loop ($t = 0$, $i = 1$), there is a cycle above every $N_0$. -/
theorem hasCycles_one : HasCycles 1 := by
  intro N0
  have h1 : N0 < 2 ^ N0 := Nat.lt_two_pow_self
  have h2 : 2 ^ N0 ≤ 2 ^ (N0 + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨2 ^ (N0 + 5) + 5, 2 ^ (N0 + 5) + 5, 1, 0, le_rfl, ?_, rfl, ?_, ?_⟩
  · rw [Function.iterate_one]; exact cnt_self1 N0
  · intro j hj
    obtain rfl : j = 0 := by omega
    simp only [Function.iterate_zero, id_eq]
    omega
  · intro j hj; omega

/-- $b = 2$: the same. -/
theorem hasCycles_two : HasCycles 2 := by
  intro N0
  have h1 : N0 < 2 ^ N0 := Nat.lt_two_pow_self
  have h2 : 2 ^ N0 ≤ 2 ^ (N0 + 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨2 ^ (N0 + 7) + 11, 2 ^ (N0 + 7) + 11, 1, 0, le_rfl, ?_, rfl, ?_, ?_⟩
  · rw [Function.iterate_one]; exact cnt_self2 N0
  · intro j hj
    obtain rfl : j = 0 := by omega
    simp only [Function.iterate_zero, id_eq]
    omega
  · intro j hj; omega

end Collatz.Buchi.R3.Z50
