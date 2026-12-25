/-
An implementation of module `U_TAUT`.
-/
import CollatzProof.Buchi.R3.Z01b.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-- The prefix form: `trun` splits along concatenation of words. -/
theorem trun_append (ph : ℕ) (a b : List Bool) :
    trun ph (a ++ b) = ((trun (trun ph a).1 b).1, (trun ph a).2 ++ (trun (trun ph a).1 b).2) := by
  induction a generalizing ph with
  | nil => simp [trun]
  | cons c a ih => simp [trun, ih, List.append_assoc]

/-- The state stays in 0–4. -/
theorem trun_lt (ph : ℕ) (hph : ph ≤ 4) (w : List Bool) : (trun ph w).1 ≤ 4 := by
  induction w generalizing ph with
  | nil => simpa [trun] using hph
  | cons b w ih =>
    simp only [trun]
    apply ih
    rcases b with _ | _ <;> unfold tstep <;> split_ifs <;> simp <;> omega

namespace UTAUT

lemma trun_one (w : List Bool) : trun 1 w = (1, w) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [trun, tstep, ih]

/-- Long addition with carry `ph - 2`. -/
lemma trun_carry (n : ℕ) : ∀ ph, 2 ≤ ph → ph ≤ 4 →
    (trun ph (Nat.bits n)).2 ++ tflush (trun ph (Nat.bits n)).1 = Nat.bits (ph - 2 + 3 * n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ph h2 h4
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · interval_cases ph <;> simp [trun, tflush, Nat.zero_bits, Nat.one_bits] <;> decide
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hk : k ≠ 0 := by omega
      have hk' : k < 2 * k := by omega
      rw [Nat.bit0_bits k hk]
      interval_cases ph
      · have ht : tstep 2 false = (2, [false]) := rfl
        simp only [trun, ht, List.append_assoc, ih k hk' 2 le_rfl (by norm_num)]
        rw [show 2 - 2 + 3 * (2 * k) = 2 * (2 - 2 + 3 * k) by omega, Nat.bit0_bits _ (by omega)]
        rfl
      · have ht : tstep 3 false = (2, [true]) := rfl
        simp only [trun, ht, List.append_assoc, ih k hk' 2 le_rfl (by norm_num)]
        rw [show 3 - 2 + 3 * (2 * k) = 2 * (2 - 2 + 3 * k) + 1 by omega, Nat.bit1_bits]
        rfl
      · have ht : tstep 4 false = (3, [false]) := rfl
        simp only [trun, ht, List.append_assoc, ih k hk' 3 (by norm_num) (by norm_num)]
        rw [show 4 - 2 + 3 * (2 * k) = 2 * (3 - 2 + 3 * k) by omega, Nat.bit0_bits _ (by omega)]
        rfl
    · have hk' : k < 2 * k + 1 := by omega
      rw [Nat.bit1_bits k]
      interval_cases ph
      · have ht : tstep 2 true = (3, [true]) := rfl
        simp only [trun, ht, List.append_assoc, ih k hk' 3 (by norm_num) (by norm_num)]
        rw [show 2 - 2 + 3 * (2 * k + 1) = 2 * (3 - 2 + 3 * k) + 1 by omega, Nat.bit1_bits]
        rfl
      · have ht : tstep 3 true = (4, [false]) := rfl
        simp only [trun, ht, List.append_assoc, ih k hk' 4 (by norm_num) le_rfl]
        rw [show 3 - 2 + 3 * (2 * k + 1) = 2 * (4 - 2 + 3 * k) by omega, Nat.bit0_bits _ (by omega)]
        rfl
      · have ht : tstep 4 true = (4, [true]) := rfl
        simp only [trun, ht, List.append_assoc, ih k hk' 4 (by norm_num) le_rfl]
        rw [show 4 - 2 + 3 * (2 * k + 1) = 2 * (4 - 2 + 3 * k) + 1 by omega, Nat.bit1_bits]
        rfl

end UTAUT

open UTAUT in
/-- If $m \ge 1$, the digits output by `trun` followed by `tflush` give `Nat.bits (T m)`. -/
theorem trun_bits (m : ℕ) (hm : 1 ≤ m) :
    (trun 0 (Nat.bits m)).2 ++ tflush (trun 0 (Nat.bits m)).1 = Nat.bits (T m) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have hk : k ≠ 0 := by omega
    rw [Nat.bit0_bits k hk]
    have ht : tstep 0 false = (1, []) := rfl
    simp only [trun, ht, trun_one, List.nil_append]
    have hT : T (2 * k) = k := by unfold T; simp
    have hf : tflush 1 = [] := rfl
    rw [hT, hf, List.append_nil]
  · rw [Nat.bit1_bits k]
    have ht : tstep 0 true = (4, []) := rfl
    simp only [trun, ht, List.nil_append]
    rw [trun_carry k 4 (by norm_num) le_rfl]
    have hT : T (2 * k + 1) = 4 - 2 + 3 * k := by unfold T; split_ifs with h <;> omega
    rw [hT]

end Collatz.Buchi.R3.Z01b
