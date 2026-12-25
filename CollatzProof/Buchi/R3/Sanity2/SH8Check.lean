import CollatzProof.Buchi.R3.H8.Statements
import CollatzProof.Buchi.AutoWFWindow

/-! # Cross-check of the statements of H8

The declarations are in the namespace `Collatz.Buchi.R3.Sanity2.SH8`.

These are finite checks and counterexamples, not proofs of the main theorems. -/

/-! Independent cross-check of the statements in `H8/Statements.lean`. -/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Sanity2.SH8

open Collatz.Buchi
open Collatz.Buchi.R3.F56 (HD DescRet ClassUnion ContainsClass TypeT012 TypeT1 OutCycle OutWalk OutEdge)
open Collatz.Buchi.R3.H8

/-! ## 1. Concrete examples satisfying the hypotheses simultaneously (nonvacuity) -/

/-- Base 2, `≺ = <` (`ltDFA`), well-founded, transitive. Satisfies all hypotheses for an even base. -/
example : 2 ≤ 2 ∧ 2 % 2 = 0 ∧ RelRecognizedBy 2 (· < ·) ltDFA ∧
    WellFounded (· < · : ℕ → ℕ → Prop) ∧ (∀ x y z : ℕ, x < y → y < z → x < z) :=
  ⟨le_rfl, rfl, lt_relRecognized le_rfl, wellFounded_lt, fun _ _ _ => lt_trans⟩

/-- Also for the even base 6, which is not a power of 2. -/
example : 2 ≤ 6 ∧ 6 % 2 = 0 ∧ RelRecognizedBy 6 (· < ·) ltDFA :=
  ⟨by norm_num, rfl, lt_relRecognized (by norm_num)⟩

/-- Bases `2^e` (`e = 1, 3`). -/
example : RelRecognizedBy (2 ^ 1) (· < ·) ltDFA ∧ RelRecognizedBy (2 ^ 3) (· < ·) ltDFA :=
  ⟨lt_relRecognized (by norm_num), lt_relRecognized (by norm_num)⟩

/-- `ContainsClass`: the set of odd numbers contains the class `1 + 2ℕ`. If `c = 0`, then `D = univ`. -/
example : ContainsClass {n | n % 2 = 1} 1 1 ∧ (1 : ℕ) < 2 ^ 1 := by
  refine ⟨fun m => ?_, by norm_num⟩
  show (1 + 2 ^ 1 * m) % 2 = 1
  omega

example : ContainsClass Set.univ 0 0 ∧ (0 : ℕ) < 2 ^ 0 := ⟨fun _ => trivial, by norm_num⟩

/-- The set of even numbers satisfies `ContainsClass … 1 0` and `ClassUnion … 1`, and is nonempty (hypotheses of `q4even*` and `thm2Pow2`). -/
example : (∀ n, n % 2 = 0 → n ∈ ({n | n % 2 = 0} : Set ℕ)) ∧ ClassUnion {n | n % 2 = 0} 1 ∧
    ({n | n % 2 = 0} : Set ℕ).Nonempty := by
  refine ⟨fun n h => h, fun n => ?_, ⟨0, rfl⟩⟩
  show n % 2 = 0 ↔ n % 2 ^ 1 % 2 = 0
  simp

/-- The hypothesis `TypeT012` of `thm2Pow2_stmt`: `D = univ` with `c = 1` has no outside vertex, so it is of type T1 (hence T012). -/
example : ClassUnion Set.univ 1 ∧ (Set.univ : Set ℕ).Nonempty ∧ TypeT012 Set.univ 1 := by
  refine ⟨fun _ => ⟨fun _ => trivial, fun _ => trivial⟩, ⟨0, trivial⟩, Or.inl ?_⟩
  intro L p hC
  exact absurd trivial (hC.2.2 0 hC.1).2.2.1

/-! ## 2. A concrete instance of the conclusion (`≺ = <`, `B = 2`, `c = 1`, `d0 = 0`): `x = 7`, `t = 3` -/

example : ∃ x t, 1 ≤ t ∧ (∀ i, i ≤ t → 2 < T^[i] x) ∧ T^[t] x % 2 ^ 1 = 0 ∧ ¬ (T^[t] x < x) := by
  refine ⟨7, 3, by norm_num, ?_, by decide, by decide⟩
  intro i hi
  interval_cases i <;> decide

/-! ## 3. Dropping a hypothesis gives a false statement: dropping well-foundedness (`R = True`, every pair accepted) -/

def allDFA : DFA (ℕ × ℕ) Unit := ⟨fun _ _ => (), (), Set.univ⟩

lemma all_rec (k : ℕ) : RelRecognizedBy k (fun _ _ => True) allDFA := by
  intro y x
  simp [allDFA, DFA.mem_accepts]

/-- `guardHit_stmt` without the well-foundedness hypothesis is false (if `R` is the full relation, `¬ R` never holds). -/
example : ¬ (∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k → k % 2 = 0 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      ∀ (B c d0 : ℕ), d0 < 2 ^ c →
        ∃ x t, 1 ≤ t ∧ (∀ i, i ≤ t → B < T^[i] x) ∧ T^[t] x % 2 ^ c = d0 ∧ ¬ R (T^[t] x) x) := by
  intro h
  obtain ⟨x, t, -, -, -, hn⟩ := h (k := 2) le_rfl rfl (all_rec 2) 0 0 0 (by norm_num)
  exact hn trivial

/-! ## 4. Controls on the map: the statements with `T` replaced by a general `f` -/

def guardHitF.{u} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → k % 2 = 0 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
      ∀ (B c d0 : ℕ), d0 < 2 ^ c →
        ∃ x t, 1 ≤ t ∧ (∀ i, i ≤ t → B < f^[i] x) ∧ f^[t] x % 2 ^ c = d0 ∧ ¬ R (f^[t] x) x

def HDBF (f : ℕ → ℕ) (D : Set ℕ) (R : ℕ → ℕ → Prop) (B : ℕ) : Prop :=
  ∀ z s, z ∈ D → 1 ≤ s → f^[s] z ∈ D → (∀ i, i ≤ s → B < f^[i] z) → R (f^[s] z) z

def evenGuardF.{u} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → k % 2 = 0 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, d0 < 2 ^ c → ContainsClass D c d0 → ∀ B, ¬ HDBF f D R B

/-- With `f = T` they are definitionally the original statements. -/
example : guardHitF.{0} T ↔ guardHit_stmt.{0} := Iff.rfl
example : evenGuardF.{0} T ↔ evenGuard_stmt.{0} := Iff.rfl

lemma half_iter (t x : ℕ) : (fun n => n / 2)^[t] x = x / 2 ^ t := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

lemma half_lt {t x : ℕ} (ht : 1 ≤ t) (hx : 0 < x) : x / 2 ^ t < x :=
  Nat.div_lt_self hx (Nat.one_lt_two_pow (by omega))

/-- With `⌊n/2⌋` in place of `T`, the form of `guardHit_stmt` is false (`≺ = <`, `B = c = d0 = 0`). -/
theorem guardHitF_half_false : ¬ guardHitF.{0} (fun n => n / 2) := by
  intro h
  obtain ⟨x, t, ht, hB, -, hn⟩ :=
    h (k := 2) le_rfl rfl (lt_relRecognized le_rfl) wellFounded_lt 0 0 0 (by norm_num)
  have hx : 0 < x := by simpa using hB 0 (Nat.zero_le _)
  rw [half_iter] at hn
  exact hn (half_lt ht hx)

/-- With `⌊n/2⌋` in place of `T`, the form of `evenGuard_stmt` is false as well (`D = ℕ`, `B = 0`). -/
theorem evenGuardF_half_false : ¬ evenGuardF.{0} (fun n => n / 2) := by
  intro h
  refine h (k := 2) le_rfl rfl (lt_relRecognized le_rfl) wellFounded_lt (D := Set.univ)
    (c := 0) (d0 := 0) (by norm_num) (fun _ => trivial) 0 ?_
  intro z s _ hs _ hB
  have hz : 0 < z := by simpa using hB 0 (Nat.zero_le _)
  show (fun n => n / 2)^[s] z < z
  rw [half_iter]; exact half_lt hs hz

/-- With the identity map, the form of `guardHit_stmt` is trivially true (irreflexivity from well-foundedness): a control that does not use the dynamics. -/
theorem guardHitF_id : guardHitF.{0} id := by
  intro τ _ k _ _ R N _ hwf B c d0 hd0
  refine ⟨d0 + 2 ^ c * (B + 1), 1, le_rfl, fun i _ => ?_, ?_, ?_⟩
  · rw [Function.iterate_id]; simp only [id]
    have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    nlinarith
  · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
  · simpa using hwf.irrefl.irrefl _

/-! ## 5. Relative strength of the statements (`HDB` is monotone in `B`; `∀ B, ¬ HDB` is the strongest form) -/

example {D : Set ℕ} {R : ℕ → ℕ → Prop} {B B' : ℕ} (hBB : B ≤ B') (h : HDB D R B) : HDB D R B' :=
  fun z s hz hs hsD hB => h z s hz hs hsD (fun i hi => lt_of_le_of_lt hBB (hB i hi))

/-- `DescRetB … 2` is the same as `DescRet`. -/
example (D : Set ℕ) (R : ℕ → ℕ → Prop) : DescRetB D R 2 ↔ DescRet D R := Iff.rfl

/-- How the congruence in `guardHit` is written: under `d0 < 2^c`, `% = d0` is equivalent to `≡ d0 [MOD 2^c]`. -/
example (y c d0 : ℕ) (hd0 : d0 < 2 ^ c) : y % 2 ^ c = d0 ↔ y ≡ d0 [MOD 2 ^ c] := by
  unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hd0]

/-- From `evenGuard_stmt`, the negation of (H_D) for an even base (without transitivity), a union of classes and nonempty `D` follows at once (the type-T3 case,
which has no Lean name of its own). -/
theorem evenHD_of (hE : evenGuard_stmt.{0}) {τ : Type} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    (hev : k % 2 = 0) {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (hwf : WellFounded R) {D : Set ℕ} {c : ℕ} (hDc : ClassUnion D c) (hne : D.Nonempty) :
    ¬ HD D R := by
  obtain ⟨d, hd⟩ := hne
  exact fun hH => hE hk hev hN hwf (Nat.mod_lt _ (by positivity))
    (containsClass_of_classUnion hDc hd) 2 (hdb_of_hd hH)

/-! ## 6. A short proof attempt: if `c = 0` (no class condition) and `R` is transitive, the claim follows at once from the existing `autoWF_window` (r = 1).
Without transitivity, or with `c ≥ 1` (landing in a class), this route does not work. -/
theorem guardHit_c0_trans {τ : Type} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (B : ℕ) :
    ∃ x t, 1 ≤ t ∧ (∀ i, i ≤ t → B < T^[i] x) ∧ T^[t] x % 2 ^ 0 = 0 ∧ ¬ R (T^[t] x) x := by
  obtain ⟨x, hB, hd⟩ := AutoWFWindow.autoWF_window hk hN htrans hwf B 1 le_rfl
  exact ⟨x, 1, le_rfl, hB, Nat.mod_one _, hd 1 le_rfl le_rfl⟩

end Collatz.Buchi.R3.Sanity2.SH8

