/-
The module `U_FAM` of `R3/Z50` (part of the proof of `Z50.claimA_stmt` and `Z50.claimB_stmt`).
It builds on the modules imported below.
-/
import CollatzProof.Buchi.R3.Z50.Statements
import CollatzProof.Buchi.R3.Z50.Defs
import CollatzProof.Buchi.R3.Z50.U_BASEW
import CollatzProof.Buchi.R3.Z50.U_PUMP
import CollatzProof.Buchi.R3.Z50.U_SELF
import CollatzProof.Buchi.AutoWFOdd
import CollatzProof.Buchi.TopShort

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z50

open Collatz.Buchi
open Filter Topology

/-- The case $j = 2$ of `AutoWF.T_iter_mersenne_mul`. -/
theorem T2_mersenne_mul (W k : ℕ) (hW : 1 ≤ W) (hk : 2 ≤ k) :
    T^[2] (2 ^ k * W - 1) = 9 * 2 ^ (k - 2) * W - 1 := by
  rw [AutoWF.T_iter_mersenne_mul k W hW 2 hk]
  norm_num

/-- The word of $T^2(x_k)$ is $\mathrm{bin}(9W - 1)\,1^{k-2}$ ($k = b + 1 + j$). -/
theorem wd_T2_fam (b W j : ℕ) (hb : 1 ≤ b) (hW : 1 ≤ W) :
    wd (T^[2] (2 ^ (b + 1 + j) * W - 1)) = wd (9 * W - 1) ++ List.replicate (b - 1 + j) true := by
  rw [T2_mersenne_mul W (b + 1 + j) hW (by omega), show b + 1 + j - 2 = b - 1 + j by omega]
  have hA : 1 ≤ 9 * W := by omega
  have hP : 1 ≤ 2 ^ (b - 1 + j) := Nat.one_le_two_pow
  have h : 9 * 2 ^ (b - 1 + j) * W - 1 = (9 * W - 1) * 2 ^ (b - 1 + j) + (2 ^ (b - 1 + j) - 1) := by
    rw [show 9 * 2 ^ (b - 1 + j) * W = (9 * W) * 2 ^ (b - 1 + j) by ring]
    generalize 9 * W = A at hA ⊢
    generalize 2 ^ (b - 1 + j) = P at hP ⊢
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hA
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hP
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    ring_nf
    omega
  rw [h, wd_shift_ones]

/-- The word of $y_k = 2x_k$ is $\mathrm{bin}(W - 1)\,1^k\,0$ ($W \ge 2$; $W - 1$ need not be even). -/
theorem wd_y_fam (W k : ℕ) (hW : 2 ≤ W) :
    wd (2 * (2 ^ k * W - 1)) = wd (W - 1) ++ List.replicate k true ++ [false] := by
  have hA : 1 ≤ W := by omega
  have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h : 2 ^ k * W - 1 = (W - 1) * 2 ^ k + (2 ^ k - 1) := by
    rw [mul_comm]
    generalize 2 ^ k = P at hP ⊢
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hA
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hP
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    ring_nf
    omega
  have hne : 2 ^ k * W - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ k * W := le_trans hW (Nat.le_mul_of_pos_left _ hP)
    omega
  rw [wd_two_mul _ hne, h, wd_shift_ones]

/-- $T(y_k) = x_k$ ($t = 1$). -/
theorem T_y_fam (W k : ℕ) : T^[1] (2 * (2 ^ k * W - 1)) = 2 ^ k * W - 1 := by
  simp only [Function.iterate_one]
  unfold T
  rw [if_pos (by omega)]
  omega

/-- The points of the cycle are at least $x_k$ ($j \le k$). -/
theorem le_T_iter_fam (W k j : ℕ) (hW : 1 ≤ W) (hj : j ≤ k) : 2 ^ k * W - 1 ≤ T^[j] (2 ^ k * W - 1) := by
  rw [AutoWF.T_iter_mersenne_mul k W hW j hj]
  have h1 : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add]; congr 1; omega
  have h2 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) _
  have h3 : 2 ^ k * W ≤ 3 ^ j * 2 ^ (k - j) * W := by
    rw [h1]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  omega

/-- The agreement of the lists of windows in the base case ($k = i + b - 1 = b + 1$, the least $k_0$ allowed by the condition $k_0 \ge i + b - 1$). -/
def FamBase (b W : ℕ) : Prop :=
  (wins b (wd (9 * W - 1) ++ List.replicate (b - 1) true)).Perm
    (wins b (wd (W - 1) ++ List.replicate (b + 1) true ++ [false]))

/-- From the base case, extend by pumping to all $k = b + 1 + j$, and take a cycle above $N_0$ with $j = N_0$. -/
theorem hasCycles_of_base (b W : ℕ) (hb : 1 ≤ b) (hW : 2 ≤ W) (h : FamBase b W) : HasCycles b := by
  intro N0
  have hb1 : b - 1 ≤ b - 1 := le_rfl
  refine ⟨2 ^ (b + 1 + N0) * W - 1, 2 * (2 ^ (b + 1 + N0) * W - 1), 2, 1, by norm_num, ?_, ?_, ?_, ?_⟩
  · apply cnt_eq_of_perm
    rw [wd_T2_fam b W N0 hb (by omega), wd_y_fam W _ hW]
    have h := perm_pump_both b hb (wd (9 * W - 1)) [] (wd (W - 1)) [false] true (b - 1) (b + 1)
      le_rfl (by omega) (by simpa [FamBase] using h) N0
    simpa [show b + 1 + N0 = b + 1 + N0 from rfl, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  · exact T_y_fam W _
  · intro j hj
    have h1 := le_T_iter_fam W (b + 1 + N0) j (by omega) (by omega)
    have h2 : N0 + 1 < 2 ^ (b + 1 + N0) := by
      have : b + 1 + N0 < 2 ^ (b + 1 + N0) := Nat.lt_two_pow_self
      omega
    have h3 : 2 ^ (b + 1 + N0) ≤ 2 ^ (b + 1 + N0) * W := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have h2 : N0 + 1 < 2 ^ (b + 1 + N0) := by
      have : b + 1 + N0 < 2 ^ (b + 1 + N0) := Nat.lt_two_pow_self
      omega
    have h3 : 2 ^ (b + 1 + N0) ≤ 2 ^ (b + 1 + N0) * W := Nat.le_mul_of_pos_right _ (by omega)
    simp only [Function.iterate_zero, id_eq]
    omega

/-- The first row of the table of the written proof ($W = 355$). Closed by the kernel with `decide`. -/
theorem famBase3 : FamBase 3 355 := by
  unfold FamBase; decide

/-- The second row of the table of the written proof ($W = 7$). -/
theorem famBase4 : FamBase 4 7 := by
  unfold FamBase; decide

/-- The third row of the table of the written proof ($W = 1844911$). -/
theorem famBase5 : FamBase 5 1844911 := by
  unfold FamBase; decide

end Collatz.Buchi.R3.Z50
