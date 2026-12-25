/-
Shared definitions of `H7` (no `sorry`).

Definitions shared by the modules, and small lemmas that do not depend on the base.
The statements are in `Statements.lean`. The modules of `F12` are imported here in one place
(`F2` and `F1C` contain all of `F12` transitively). The `private` declarations of `F12` cannot be used from other files, so
those needed in a module are copied into that module (see the docstring of each module).
-/
import CollatzProof.Buchi.R3.H7.Statements
import CollatzProof.Buchi.R3.F12.F2
import CollatzProof.Buchi.R3.F12.F1C

set_option autoImplicit false

namespace Collatz.Buchi.R3.H7

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.F12

/-! ## Parity words (`parity_word` in the written proof) -/

/-- The number $S$ of odd steps of a parity word $\pi$ (`true` is an odd step). -/
def oddCt (π : List Bool) : ℕ := π.count true

/-- $c_\pi = \sum_{i=1}^{S} 3^{S-i}2^{t_i}$ in the written proof ($t_1 < \dots < t_S$ the odd positions), written recursively from the head of the word:
$c_{b\pi} = [b]\,3^{S(\pi)} + 2c_\pi$. (The form of $2^{j}T^{j}x = 3^{S}x + c_\pi$ split at the first step.) -/
def cw : List Bool → ℕ
  | [] => 0
  | b :: π => (if b then 3 ^ oddCt π else 0) + 2 * cw π

lemma cw_nil : cw [] = 0 := rfl

lemma cw_cons (b : Bool) (π : List Bool) :
    cw (b :: π) = (if b then 3 ^ oddCt π else 0) + 2 * cw π := rfl

lemma oddCt_cons (b : Bool) (π : List Bool) : oddCt (b :: π) = (if b then 1 else 0) + oddCt π := by
  unfold oddCt
  cases b <;> simp; omega

/-- Check: for $\pi = (1, 1)$, $c_\pi = 3\cdot 2^0 + 2^1 = 5$; for $\pi = (0, 1)$, $2$. -/
example : cw [true, true] = 5 ∧ cw [false, true] = 2 ∧ cw [true] = 1 := by decide

/-! ## The mantissa window (the same expressions as the `private` `wlo`, `whi` of `F2.lean` in `F12`) -/

/-- The lower end $\log_k p - (\lvert p\rvert - 1)$ of the mantissa window of the prefix $p$. -/
noncomputable def mlo (k p : ℕ) : ℝ := Real.logb k p - ((nd k p : ℝ) - 1)

/-- The upper end $\log_k(p+1) - (\lvert p\rvert - 1)$ of the mantissa window of the prefix $p$. -/
noncomputable def mhi (k p : ℕ) : ℝ := Real.logb k ((p : ℝ) + 1) - ((nd k p : ℝ) - 1)

/-! ## Small estimates for the map $T$ (copies of `private` lemmas of `F12`; independent of the base) -/

lemma h7_T_le (y : ℕ) : T y ≤ 2 * y := by
  unfold T; split_ifs <;> omega

lemma h7_T_iter_le (i : ℕ) : ∀ y, T^[i] y ≤ 2 ^ i * y := by
  induction i with
  | zero => intro y; simp
  | succ i ih =>
    intro y
    rw [Function.iterate_succ_apply']
    calc T (T^[i] y) ≤ 2 * T^[i] y := h7_T_le _
      _ ≤ 2 * (2 ^ i * y) := Nat.mul_le_mul_left _ (ih y)
      _ = 2 ^ (i + 1) * y := by ring

/-- $T^{i}(2^fb) = 2^{f-i}b$ ($i \le f$). -/
lemma h7_T_iter_two_pow_mul {f i : ℕ} (hi : i ≤ f) (b : ℕ) :
    T^[i] (2 ^ f * b) = 2 ^ (f - i) * b := by
  have : 2 ^ f * b = 2 ^ i * (2 ^ (f - i) * b) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [this, T_iter_two_pow_mul]

/-- Concatenation: $(\alpha\omega)(u) = \omega(\alpha(u))$ (`ω ++ α` in Lean). -/
lemma h7_wv_append (k : ℕ) (ω α : List ℕ) (u : ℕ) : wv k (ω ++ α) u = wv k ω (wv k α u) := by
  unfold wv
  rw [List.length_append, Nat.ofDigits_append, pow_add]
  ring

lemma h7_le_wv (k : ℕ) (hk : 1 ≤ k) (w : List ℕ) (u : ℕ) : u ≤ wv k w u := by
  unfold wv
  have : u ≤ k ^ w.length * u := Nat.le_mul_of_pos_left u (Nat.pow_pos (by omega))
  omega

end Collatz.Buchi.R3.H7
