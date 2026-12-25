import CollatzProof.Buchi.R3.Paper2
import CollatzProof.Buchi.R3.F12.Sanity

/-! # Statement checks for H5–H8 and Wide: examples satisfying the hypotheses simultaneously

The declarations are in the namespace `Collatz.Buchi.R3.Sanity2.VA2`.

These are finite checks and counterexamples, not proofs of the main theorems. -/

/-!
Nonvacuity: examples satisfying the hypotheses of the main theorems of H5, H6, H7, H8 and Wide simultaneously.
Each `example` shows that all hypotheses of a main-theorem statement (with the quantified variables instantiated) hold at the same time.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Sanity2.VA2

open Collatz.Buchi Collatz.Buchi.R3

/-! ## Common examples: `<` in bases 2, 3, 6 (`ltDFA`) -/

lemma ltPack (k : ℕ) (hk : 2 ≤ k) : RelRecognizedBy k (· < ·) ltDFA ∧
    (∀ x y z : ℕ, x < y → y < z → x < z) ∧ WellFounded (· < · : ℕ → ℕ → Prop) ∧ (∀ x : ℕ, ¬ x < x) :=
  ⟨lt_relRecognized hk, fun _ _ _ => lt_trans, wellFounded_lt, fun x => lt_irrefl x⟩

/-! ## H5 -/

-- cnt, optC_lower, noteFracLower: k = 2 (even), R = <, B = 0
example : 2 ≤ 2 ∧ Even 2 ∧ RelRecognizedBy 2 (· < ·) ltDFA ∧
    (∀ x y z : ℕ, x < y → y < z → x < z) ∧ WellFounded (· < · : ℕ → ℕ → Prop) :=
  ⟨le_rfl, even_two, (ltPack 2 le_rfl).1, (ltPack 2 le_rfl).2.1, (ltPack 2 le_rfl).2.2.1⟩
-- also for k = 4
example : 2 ≤ 4 ∧ Even 4 ∧ RelRecognizedBy 4 (· < ·) ltDFA := ⟨by norm_num, ⟨2, rfl⟩, lt_relRecognized (by norm_num)⟩
-- optA, optB, optC_eq, noteFracUpper: k = 2, n = 200
example : 2 ≤ 2 ∧ Even 2 ∧ 200 ≤ 200 := ⟨le_rfl, even_two, le_rfl⟩
-- The main theorem actually yields values in a concrete case (a nonvacuous conclusion)
example : ∃ C d T0 : ℕ, ∀ Ts : ℕ, T0 ≤ Ts → ∃ n, Ts ≤ n ∧ n ≤ Ts + C ∧
    (2 / 2) ^ n * n.choose (H5.kn n) ≤ n ^ d * H5.FCount 2 0 (· < ·) n :=
  Paper2.r3w2_H5_cnt.{0} (τ := Fin 2) le_rfl even_two (lt_relRecognized le_rfl)
    (fun _ _ _ => lt_trans) wellFounded_lt 0

/-! ## H6 -/

-- za: the empty relation (the example in the statement file, copied and rebuilt here)
example : H6.RelRecognizedByZ (fun _ _ => False) (⟨fun _ _ => (), (), ∅⟩ : DFA (ℕ × ℕ) Unit) ∧
    (∀ x y z : ℕ, (fun _ _ => False) x y → (fun _ _ => False) y z → (fun _ _ : ℕ => False) x z) ∧
    WellFounded (fun _ _ : ℕ => False) := by
  refine ⟨fun y x => ?_, fun _ _ _ h _ => h, ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩⟩
  simp [DFA.mem_accepts]
-- za_msb: the same machine (it has no accepting state, so it accepts no reversed word either)
example : H6.RelRecognizedByZMsb (fun _ _ => False) (⟨fun _ _ => (), (), ∅⟩ : DFA (ℕ × ℕ) Unit) := by
  intro y x
  simp [DFA.mem_accepts]
-- Also for a nonempty relation: the machine accepting every pair and the full relation (not well-founded, so it does not satisfy the hypotheses of `za`.
-- Note on the control: without well-foundedness the hypotheses can be met, and the conclusion is false)
example : H6.RelRecognizedByZ (fun _ _ => True) (⟨fun _ _ => (), (), Set.univ⟩ : DFA (ℕ × ℕ) Unit) ∧
    ∀ n, 2 < n → (fun _ _ : ℕ => True) (T n) n := by
  refine ⟨fun y x => ?_, fun _ _ => trivial⟩
  simp [DFA.mem_accepts]

/-! ## H7 -/

-- thm2sharp, cor2sharp (the every-base and base-2^e forms): k = 2 = 2^1, R = < (transitive, irreflexive), K = 1
example : (2 ≤ 2) ∧ H7.PowTwoBase 2 ∧ RelRecognizedBy 2 (· < ·) ltDFA ∧
    (∀ x y z : ℕ, x < y → y < z → x < z) ∧ (∀ x : ℕ, ¬ x < x) ∧ 1 ≤ 1 :=
  ⟨le_rfl, ⟨1, le_rfl, rfl⟩, (ltPack 2 le_rfl).1, (ltPack 2 le_rfl).2.1, (ltPack 2 le_rfl).2.2.2, le_rfl⟩
-- thm3k: R = the full relation (`∃ _ : Fin 1, True`, `allDFA`) covers the eligible pairs
example : RelRecognizedBy 2 (fun _ _ => ∃ _ : Fin 1, True) F12.allDFA ∧
    ∀ x t, F12.Eligible 0 1 x t → (fun _ _ : ℕ => ∃ _ : Fin 1, True) (T^[t] x) x :=
  ⟨F12.Sanity.all_rec1 2, fun _ _ _ => ⟨0, trivial⟩⟩
-- cor3k_disj: the same R as for thm3k, and m = 0 (W is the empty family; well-foundedness is trivial)
example : ∀ l : Fin 0, WellFounded ((fun l : Fin 0 => l.elim0) l : ℕ → ℕ → Prop) := fun l => l.elim0
-- cor3k_auto, cor3k_Mfull: m = 1, W 0 = <, the union is automatic by lt_rec1
example : (∀ l : Fin 1, WellFounded ((fun _ y x => y < x) l : ℕ → ℕ → Prop)) ∧
    RelRecognizedBy 2 (fun y x => ∃ l : Fin 1, (fun (_ : Fin 1) (y x : ℕ) => y < x) l y x) ltDFA :=
  ⟨fun _ => wellFounded_lt, F12.Sanity.lt_rec1 le_rfl⟩
-- cor3k_each, cor3k_Mfull_each: m = 1, W 0 = <, N 0 = ltDFA
example : ∀ l : Fin 1, RelRecognizedBy 2 ((fun (_ : Fin 1) (y x : ℕ) => y < x) l)
    ((fun _ => ltDFA) l) := fun _ => lt_relRecognized le_rfl
-- Eligible paths actually exist (the hypothesis of thm3k is not idle: eligible pairs exist)
example : F12.Eligible 0 1 2 1 := by
  refine ⟨le_rfl, fun i hi => ?_⟩
  interval_cases i
  · exact F12.good_two_pow (n := 1) (by norm_num)
  · show F12.Good 0 (T 2)
    have : T 2 = 1 := by decide
    rw [this]
    exact F12.good_two_pow (n := 0) (by norm_num)

/-! ## H8 -/

-- guardHit, evenGuard: k = 2 (even), R = <, c = 0, d0 = 0, D = univ
example : 2 ≤ 2 ∧ 2 % 2 = 0 ∧ RelRecognizedBy 2 (· < ·) ltDFA ∧ WellFounded (· < · : ℕ → ℕ → Prop) ∧
    0 < 2 ^ 0 ∧ F56.ContainsClass Set.univ 0 0 :=
  ⟨le_rfl, rfl, (ltPack 2 le_rfl).1, wellFounded_lt, by norm_num, F56.Sanity.containsClass_univ 0 0⟩
-- guardHit with k = 4, c = 3, d0 = 5 (a nontrivial class with `d0 < 2^c`)
example : 0 < 1 ∧ 5 < 2 ^ 3 ∧ RelRecognizedBy 4 (· < ·) ltDFA := ⟨one_pos, by norm_num, lt_relRecognized (by norm_num)⟩
-- thm1Pow2, thm1All: e = 1, c = 1, d0 = 0
example : 1 ≤ 1 ∧ RelRecognizedBy (2 ^ 1) (· < ·) ltDFA ∧ 1 ≤ 1 ∧ 0 < 2 ^ 1 ∧ F56.ContainsClass Set.univ 1 0 :=
  ⟨le_rfl, lt_relRecognized (by norm_num), le_rfl, by norm_num, F56.Sanity.containsClass_univ 1 0⟩
-- thm2Pow2: ClassUnion univ 1, nonempty, TypeT012 (type T1)
example : F56.ClassUnion Set.univ 1 ∧ (Set.univ : Set ℕ).Nonempty ∧ F56.TypeT012 Set.univ 1 :=
  ⟨F56.Sanity.classUnion_univ 1, ⟨0, trivial⟩, Or.inl (F56.Sanity.typeT1_univ 1)⟩
-- Also for a nontrivial D: D = the odd numbers (c = 1, d0 = 1) contains a class and is a union of classes
example : F56.ContainsClass {n | n % 2 = 1} 1 1 ∧ F56.ClassUnion {n | n % 2 = 1} 1 := by
  refine ⟨fun m => ?_, fun n => ?_⟩
  · show (1 + 2 ^ 1 * m) % 2 = 1
    omega
  · show n % 2 = 1 ↔ n % 2 ^ 1 % 2 = 1
    simp
-- q4entPow2: ClassUnion univ 0, nonempty
example : F56.ClassUnion Set.univ 0 ∧ (Set.univ : Set ℕ).Nonempty := ⟨F56.Sanity.classUnion_univ 0, ⟨0, trivial⟩⟩
-- q4evenAll, q4evenPow2: D = univ ⊇ the even numbers
example : ∀ n : ℕ, n % 2 = 0 → n ∈ (Set.univ : Set ℕ) := fun _ _ => trivial

/-! ## Wide -/

-- accSeg: D = univ ⊇ the odd numbers; windowCh, windowChExists: k = 2, R = <
example : ∀ n : ℕ, n % 2 = 1 → n ∈ (Set.univ : Set ℕ) := fun _ _ => trivial
-- thm0: ClassUnion univ 1, TypeT0 univ 1
example : F56.ClassUnion Set.univ 1 ∧ F56.TypeT0 Set.univ 1 :=
  ⟨F56.Sanity.classUnion_univ 1, F56.Sanity.typeT0_univ 1⟩
-- thm1: k = 3 (odd)
example : 3 ≤ 3 ∧ 3 % 2 = 1 ∧ RelRecognizedBy 3 (· < ·) ltDFA := ⟨le_rfl, rfl, lt_relRecognized (by norm_num)⟩
-- thm2: e = 1, k' = 3, k = 6
example : 1 ≤ 1 ∧ 3 ≤ 3 ∧ 3 % 2 = 1 ∧ 6 = 2 ^ 1 * 3 ∧ RelRecognizedBy 6 (· < ·) ltDFA :=
  ⟨le_rfl, le_rfl, rfl, rfl, lt_relRecognized (by norm_num)⟩
-- thm3: e = 1, TypeT1 univ 1
example : F56.TypeT1 Set.univ 1 := F56.Sanity.typeT1_univ 1
-- wtop: comparing numbers of digits, leading-digit alignment (lenRel)
example : TopShort.RelRecognizedTop 2 (F56.Sanity.lenRel 2) TopShort.lenDFA ∧
    (∀ x y z, F56.Sanity.lenRel 2 x y → F56.Sanity.lenRel 2 y z → F56.Sanity.lenRel 2 x z) ∧
    WellFounded (F56.Sanity.lenRel 2) :=
  ⟨F56.Sanity.lenRel_recTop 2, F56.Sanity.lenRel_trans 2, F56.Sanity.lenRel_wf 2⟩

end Collatz.Buchi.R3.Sanity2.VA2
