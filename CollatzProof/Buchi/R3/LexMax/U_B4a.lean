/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_B4a`: the carry machine (the normalized form of stage 2 of LEXMAX 4 in the written proof).
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UB4a`.

* `carry_run`: the stage-2 machine `carryDFA A B W` (states `t ∈ [-W, W]`, transition `t ↦ ⌈(t - Aη + Bξ)/2⌉` truncated, acceptance `0 < t`),
  under `A ≤ W + 1` and `B ≤ W`, reads a digit word `w` and checks "`A·val₁ w - B·val₂ w < t`". Induction on words (generalizing `t`).
  The interval `[-W, W]` is closed under the transitions, so the truncation has no effect. Integer lemma `2u < z ↔ u < (z+1)/2` (`/` on `Int` is floor).
* `pad_of_val`: a machine recognizing by values recognizes treating paddings the same way (`PadRecognizedBy 2`).
  `encPair 2 y x ++ replicate p (0,0)` is a digit word, and the values of the two tracks are `y` and `x` (padding 0s do not change the values).
-/
import CollatzProof.Buchi.R3.LexMax.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

namespace UB4a

/-- The value after removing the first letter (track 1). -/
lemma val1_cons (p : ℕ × ℕ) (w : List (ℕ × ℕ)) : val1 (p :: w) = p.1 + 2 * val1 w := by
  simp [val1, Nat.ofDigits_cons]

/-- The value after removing the first letter (track 2). -/
lemma val2_cons (p : ℕ × ℕ) (w : List (ℕ × ℕ)) : val2 (p :: w) = p.2 + 2 * val2 w := by
  simp [val2, Nat.ofDigits_cons]

/-- The product of a digit `a < 2` and a coefficient `A` lies in `[0, A]` (as integers). -/
lemma mul_digit_bounds (A a : ℕ) (ha : a < 2) : 0 ≤ (A : ℤ) * (a : ℤ) ∧ (A : ℤ) * (a : ℤ) ≤ A := by
  interval_cases a <;> simp

/-- The arithmetic of one step: the truncation has no effect, and `2u < z ↔ u < (z+1)/2`. -/
lemma step_arith (A B W : ℕ) (hA : A ≤ W + 1) (hB : B ≤ W) (t : ℤ) (ht1 : -(W : ℤ) ≤ t)
    (ht2 : t ≤ W) (Aa Bb X Y : ℤ) (hAa0 : 0 ≤ Aa) (hAa1 : Aa ≤ A) (hBb0 : 0 ≤ Bb) (hBb1 : Bb ≤ B) :
    X - Y < max (-(W : ℤ)) (min (W : ℤ) ((t - Aa + Bb + 1) / 2)) ↔ Aa + 2 * X - (Bb + 2 * Y) < t := by
  omega

end UB4a

open UB4a in
theorem pad_of_val {τ : Type*} (R : ℕ → ℕ → Prop) (M : DFA (ℕ × ℕ) τ) (h : ValRecognizedBy R M) :
    PadRecognizedBy 2 R M := by
  intro y x p
  have hbit : BitWord (encPair 2 y x ++ List.replicate p (0, 0)) := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact encPair_digits_lt (le_refl 2) y x q hq
    · rw [List.eq_of_mem_replicate hq]
      exact ⟨by norm_num, by norm_num⟩
  rw [h _ hbit]
  have h1 : val1 (encPair 2 y x ++ List.replicate p (0, 0)) = y := by
    simp only [val1, List.map_append, map_fst_encPair, List.map_replicate, Nat.ofDigits_append,
      Nat.ofDigits_replicate_zero, Nat.ofDigits_digits, mul_zero, add_zero]
  have h2 : val2 (encPair 2 y x ++ List.replicate p (0, 0)) = x := by
    simp only [val2, List.map_append, map_snd_encPair, List.map_replicate, Nat.ofDigits_append,
      Nat.ofDigits_replicate_zero, Nat.ofDigits_digits, mul_zero, add_zero]
  rw [h1, h2]

open UB4a in
theorem carry_run (A B W : ℕ) (hA : A ≤ W + 1) (hB : B ≤ W) (t : Set.Icc (-(W : ℤ)) W)
    (w : List (ℕ × ℕ)) (hw : BitWord w) :
    (carryDFA A B W).evalFrom t w ∈ (carryDFA A B W).accept ↔
      (A : ℤ) * (val1 w : ℤ) - (B : ℤ) * (val2 w : ℤ) < (t : ℤ) := by
  induction w generalizing t with
  | nil =>
    simp [val1, val2, carryDFA]
  | cons p w ih =>
    have hp := hw p List.mem_cons_self
    have hw' : BitWord w := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    rw [DFA.evalFrom_cons, ih _ hw', val1_cons, val2_cons]
    obtain ⟨tv, ht1, ht2⟩ := t
    obtain ⟨hA0, hA1⟩ := mul_digit_bounds A p.1 hp.1
    obtain ⟨hB0, hB1⟩ := mul_digit_bounds B p.2 hp.2
    have e1 : (A : ℤ) * ((p.1 + 2 * val1 w : ℕ) : ℤ) = (A : ℤ) * (p.1 : ℤ) + 2 * ((A : ℤ) * (val1 w : ℤ)) := by
      push_cast; ring
    have e2 : (B : ℤ) * ((p.2 + 2 * val2 w : ℕ) : ℤ) = (B : ℤ) * (p.2 : ℤ) + 2 * ((B : ℤ) * (val2 w : ℤ)) := by
      push_cast; ring
    rw [e1, e2]
    show (A : ℤ) * (val1 w : ℤ) - (B : ℤ) * (val2 w : ℤ) <
        max (-(W : ℤ)) (min (W : ℤ) ((tv - (A : ℤ) * (p.1 : ℤ) + (B : ℤ) * (p.2 : ℤ) + 1) / 2)) ↔ _
    exact step_arith A B W hA hB tv ht1 ht2 _ _ _ _ hA0 hA1 hB0 hB1

end Collatz.Buchi.R3.LexMax
