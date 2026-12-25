/-
Implementation of module `U_U1` of Theorem `Y6A.y6a`: the shadow formula for `T4`, growth, chains.
Written proof: (F1)(F2)(F3) in the setting of the map $\lfloor4x/3\rfloor$.
For (F1), instead of the written proof's $T_4^j(x) > (4/3)^j x/3$, the exact
$3^J (T_4^J x - 1) = 4^J (x - 1)$ ($x = 1 + 3^M D$) from the shadow formula is used.
-/
import CollatzProof.Buchi.R3.Y6A.Statements
import CollatzProof.Buchi.SyncDicho

set_option autoImplicit false

namespace Collatz.Buchi.R3.Y6A.I

open Collatz.Buchi

/-- One step of (F3) (the general form): `T4 (x + 3^n D) = T4 x + 4 * 3^(n-1) D` for `1 ≤ n`. -/
lemma T4_add (x n D : ℕ) (hn : 1 ≤ n) : T4 (x + 3 ^ n * D) = T4 x + 4 * 3 ^ (n - 1) * D := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold T4
  have h : 4 * (x + 3 ^ (m + 1) * D) = 4 * x + 3 * (4 * 3 ^ (m + 1 - 1) * D) := by
    rw [Nat.add_sub_cancel, pow_succ]; ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 3)]

lemma T4_one : T4 1 = 1 := by decide

/-- Iterating (F3) at `x = 1`: `T4^[j] (1 + 3^M D) = 1 + 4^j 3^(M-j) D` for `j ≤ M`. -/
lemma T4_iter_shadow (M D j : ℕ) (hj : j ≤ M) :
    T4^[j] (1 + 3 ^ M * D) = 1 + 4 ^ j * 3 ^ (M - j) * D := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h1 : 1 + 4 ^ j * 3 ^ (M - j) * D = 1 + 3 ^ (M - j) * (4 ^ j * D) := by ring
    rw [h1, T4_add 1 (M - j) (4 ^ j * D) (by omega), T4_one]
    have h2 : M - j - 1 = M - (j + 1) := by omega
    rw [h2]; ring

/-- If `j < M`, `T4^[j] (1 + 3^M D)` is not divisible by 3 (it does not halt). -/
lemma T4_iter_not_dvd (M D j : ℕ) (hj : j < M) : ¬ 3 ∣ T4^[j] (1 + 3 ^ M * D) := by
  rw [T4_iter_shadow M D j hj.le]
  intro h
  have h3 : 3 ∣ 4 ^ j * 3 ^ (M - j) * D := by
    obtain ⟨r, hr⟩ : ∃ r, M - j = r + 1 := ⟨M - j - 1, by omega⟩
    rw [hr, pow_succ]
    exact ⟨4 ^ j * 3 ^ r * D, by ring⟩
  have h1 : 3 ∣ 1 := (Nat.dvd_add_left h3).mp h
  omega

/-- `T4` does not decrease: `x ≤ T4^[j] x`. -/
lemma le_T4_iter (x j : ℕ) : x ≤ T4^[j] x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h : T4^[j] x ≤ T4 (T4^[j] x) := by unfold T4; omega
    omega

/-- The constant `J` (instead of the written proof's $J_N$): `1 ≤ J` and `2 * 3^J * k^(N+1) ≤ 4^J`. -/
lemma exists_J (k N : ℕ) : ∃ J, 1 ≤ J ∧ 2 * 3 ^ J * k ^ (N + 1) ≤ 4 ^ J := by
  obtain ⟨K, hK⟩ :=
    Collatz.SyncDicho.FMap.exists_pow_gt (A := 4) (D := 3) (by norm_num) (by norm_num) (2 * k ^ (N + 1))
  refine ⟨K + 1, by omega, ?_⟩
  have e1 : 2 * 3 ^ (K + 1) * k ^ (N + 1) = 3 * (2 * k ^ (N + 1) * 3 ^ K) := by ring
  have e2 : (4 : ℕ) ^ (K + 1) = 4 * 4 ^ K := by ring
  rw [e1, e2]
  omega

/-- The length form of (F1): if `D ≥ 1`, `J ≤ M` and `2 * 3^J * k^(N+1) ≤ 4^J`, then in `J` steps the number of digits grows by at least `N + 1`. -/
lemma len_T4_iter {k : ℕ} (hk : 2 ≤ k) (N M D J : ℕ) (hJ : 2 * 3 ^ J * k ^ (N + 1) ≤ 4 ^ J)
    (hJM : J ≤ M) (hD : 1 ≤ D) :
    (Nat.digits k (1 + 3 ^ M * D)).length + N + 1 ≤
      (Nat.digits k (T4^[J] (1 + 3 ^ M * D))).length := by
  rw [T4_iter_shadow M D J hJM]
  set L := (Nat.digits k (1 + 3 ^ M * D)).length with hL
  set a := 3 ^ (M - J) * D with ha
  have hM : 3 ^ M = 3 ^ J * 3 ^ (M - J) := by
    rw [← pow_add]; congr 1; omega
  have hx : 1 + 3 ^ M * D = 1 + 3 ^ J * a := by rw [hM, ha]; ring
  have hy : 1 + 4 ^ J * 3 ^ (M - J) * D = 1 + 4 ^ J * a := by rw [ha]; ring
  rw [hy]
  have ha1 : 1 ≤ a := Nat.mul_pos (pow_pos (by norm_num : (0:ℕ) < 3) _) hD
  have h3J : 1 ≤ 3 ^ J * a := Nat.mul_pos (pow_pos (by norm_num : (0:ℕ) < 3) _) ha1
  -- `k^L ≤ k * x` (`x ≠ 0`)
  have hkL : k ^ L ≤ k * (1 + 3 ^ J * a) := by
    have := Nat.base_pow_length_digits_le k (1 + 3 ^ M * D) (by omega) (by omega)
    rw [← hL, hx] at this; exact this
  -- `k^(N+1) x ≤ 4^J a`
  have hmain : k ^ (N + 1) * (1 + 3 ^ J * a) ≤ 4 ^ J * a := by
    calc k ^ (N + 1) * (1 + 3 ^ J * a) ≤ k ^ (N + 1) * (2 * (3 ^ J * a)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (2 * 3 ^ J * k ^ (N + 1)) * a := by ring
      _ ≤ 4 ^ J * a := Nat.mul_le_mul_right _ hJ
  have hkLN : k ^ (L + N) ≤ 4 ^ J * a := by
    calc k ^ (L + N) = k ^ N * k ^ L := by rw [pow_add, mul_comm]
      _ ≤ k ^ N * (k * (1 + 3 ^ J * a)) := Nat.mul_le_mul_left _ hkL
      _ = k ^ (N + 1) * (1 + 3 ^ J * a) := by ring
      _ ≤ 4 ^ J * a := hmain
  have hlt : k ^ (L + N) < k ^ (Nat.digits k (1 + 4 ^ J * a)).length :=
    lt_of_lt_of_le (by omega) (le_of_lt (Nat.lt_base_pow_length_digits (by omega)))
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < k)).mp hlt
  omega

/-- The chain of (F2): if `≺` is transitive, `Desc4 B R`, `x > B`, and the first `J` steps do not halt, then `T4^[J] x ≺ x` (`J ≥ 1`). -/
lemma chain_T4 {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z) {B : ℕ}
    (hd : Desc4 B R) (x J : ℕ) (hJ : 1 ≤ J) (hx : B < x) (hnd : ∀ i, i < J → ¬ 3 ∣ T4^[i] x) :
    R (T4^[J] x) x := by
  induction J, hJ using Nat.le_induction with
  | base => exact hd x hx (by simpa using hnd 0 (by omega))
  | succ J hJ ih =>
    have h1 : R (T4^[J] x) x := ih (fun i hi => hnd i (by omega))
    have hB : B < T4^[J] x := lt_of_lt_of_le hx (le_T4_iter x J)
    have h2 : R (T4 (T4^[J] x)) (T4^[J] x) := hd _ hB (hnd J (by omega))
    rw [Function.iterate_succ_apply']
    exact htrans _ _ _ h2 h1

end Collatz.Buchi.R3.Y6A.I
