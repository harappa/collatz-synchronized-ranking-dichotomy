import CollatzProof.Buchi.R3.F56.Main
import CollatzProof.Buchi.R3.F34.Order

/-!
# Checks of the statements of the main theorems on the return map and on most-significant-digit alignment

For the statements `*_stmt` of the main theorems in `Statements.lean`:

1. **Non-vacuity**: the hypotheses other than the negated ones ((H$_D$), descent along `T_D`) are satisfied simultaneously by concrete objects
   (`*_hyps`). Moreover, examples where dropping one hypothesis breaks the conclusion (`*_needs_*`): without well-foundedness the full relation,
   and without the hypothesis on `D` small sets or the empty set, are counterexamples. The forms without automaticity, transitivity,
   or `2 ≤ k` are false if the Collatz conjecture is true (`R_T` and its transitive closure; in base 0 every relation is recognized).
2. **Controls**: the statements `*_for f` with `T` replaced by a map `f`. `*_stmt ↔ *_for T` is unfolding of the definitions (`Iff.rfl`).
   For the map `f(n) = ⌊n/2⌋`, which has a rank (`⌊n/3⌋` for the base-3 statements), `¬ *_for f`.
3. **Use of the hypotheses**: the forms without the hypotheses that the proofs do not use (`*_wide`).

The hypotheses on transitivity, well-foundedness, automaticity, alignment, base, and `D` are all written in the type of each lemma.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F56.Sanity

open Collatz.Buchi Collatz.Buchi.R3.F56

universe u v

/-! ## 0. Tools: machines and relations -/

/-- The machine accepting everything. -/
def fullDFA (α : Type) : DFA α Unit where
  step _ _ := ()
  start := ()
  accept := Set.univ

lemma full_rec (k : ℕ) : RelRecognizedBy k (fun _ _ => True) (fullDFA (ℕ × ℕ)) := by
  intro y x
  simp [DFA.mem_accepts, fullDFA]

lemma full_recTop (k : ℕ) :
    TopShort.RelRecognizedTop k (fun _ _ => True) (fullDFA (Option ℕ × Option ℕ)) := by
  intro y x
  simp [DFA.mem_accepts, fullDFA]

lemma full_trans : ∀ x y z : ℕ, (fun _ _ : ℕ => True) x y → (fun _ _ : ℕ => True) y z →
    (fun _ _ : ℕ => True) x z := fun _ _ _ _ _ => trivial

/-- The set `ℕ` is automatic in every base `k`. -/
lemma univ_auto (k : ℕ) : SetAutomatic.{0} k Set.univ :=
  ⟨Unit, inferInstance, fullDFA ℕ, fun n => by simp [DFA.mem_accepts, fullDFA]⟩

/-- The empty set is automatic in every base `k`. -/
lemma empty_auto (k : ℕ) : SetAutomatic.{0} k (∅ : Set ℕ) :=
  ⟨Unit, inferInstance, emptyDFA ℕ, fun n => by simp [DFA.mem_accepts, emptyDFA]⟩

/-- The comparison of numbers of digits `len_k y < len_k x`. -/
def lenRel (k : ℕ) : ℕ → ℕ → Prop := fun y x => (Nat.digits k y).length < (Nat.digits k x).length

lemma lenRel_trans (k : ℕ) : ∀ x y z, lenRel k x y → lenRel k y z → lenRel k x z :=
  fun _ _ _ h1 h2 => lt_trans h1 h2

lemma lenRel_wf (k : ℕ) : WellFounded (lenRel k) :=
  InvImage.wf (fun n => (Nat.digits k n).length) Nat.lt_wfRel.wf

lemma lenRel_recTop (k : ℕ) : TopShort.RelRecognizedTop k (lenRel k) TopShort.lenDFA :=
  TopShort.len_recognized k

lemma lt_trans' : ∀ x y z : ℕ, x < y → y < z → x < z := fun _ _ _ => lt_trans

/-- In base 0 every relation is recognized (with least-significant-digit alignment): `Nat.digits 0 n` has length at most 1. -/
noncomputable def base0DFA (R : ℕ → ℕ → Prop) : DFA (ℕ × ℕ) (Option Bool) where
  step s p := match s with
    | none => some (@decide (R p.1 p.2) (Classical.propDecidable _))
    | some _ => some false
  start := none
  accept := {s | s = some true ∨ (s = none ∧ R 0 0)}

lemma base0_rec (R : ℕ → ℕ → Prop) : RelRecognizedBy 0 R (base0DFA R) := by
  intro y x
  rw [DFA.mem_accepts]
  rcases y with _ | y <;> rcases x with _ | x <;>
    simp [encPair, padTo, Nat.digits_zero_succ, DFA.eval, DFA.evalFrom, base0DFA]

/-- In base 0 every relation is also recognized with most-significant-digit alignment. -/
noncomputable def base0TopDFA (R : ℕ → ℕ → Prop) : DFA (Option ℕ × Option ℕ) (Option Bool) where
  step s p := match s with
    | none => some (@decide (R (p.1.getD 0) (p.2.getD 0)) (Classical.propDecidable _))
    | some _ => some false
  start := none
  accept := {s | s = some true ∨ (s = none ∧ R 0 0)}

lemma base0_recTop (R : ℕ → ℕ → Prop) : TopShort.RelRecognizedTop 0 R (base0TopDFA R) := by
  intro y x
  rw [DFA.mem_accepts]
  rcases y with _ | y <;> rcases x with _ | x <;>
    simp [TopShort.encTop, TopShort.digUp, Nat.digits_zero_succ, DFA.eval, DFA.evalFrom,
      base0TopDFA]

/-! ### `R_T` and its transitive closure (`R3/F34`) -/

open Collatz.Buchi.R3.F34 (RT CollatzConj orderWF orderRecLow orderRecTop)

/-- The transitive closure of `R_T`. -/
abbrev TG : ℕ → ℕ → Prop := Relation.TransGen RT

lemma TG_trans : ∀ x y z, TG x y → TG y z → TG x z := fun _ _ _ h1 h2 => h1.trans h2

lemma TG_wf (h : CollatzConj) : WellFounded TG := (orderWF.mpr h).transGen

lemma descRet_univ_RT : DescRet Set.univ RT := by
  intro n _ hn j hj
  rw [isReturn_univ hj]
  exact ⟨hn, rfl⟩

lemma descRet_univ_TG : DescRet Set.univ TG := by
  intro n hD hn j hj
  exact Relation.TransGen.single (descRet_univ_RT n hD hn j hj)

lemma HD_univ_TG : HD Set.univ TG := descHD Set.univ TG TG_trans descRet_univ_TG

/-- For `R_T` and `TG`, the conclusion of `wtop_stmt` (`B = 2`, `r = 1`) fails. -/
lemma wtop_concl_fails {R : ℕ → ℕ → Prop} (hR : ∀ x, 2 < x → R (T x) x) :
    ¬ ∃ x, (∀ i, i ≤ 1 → 2 < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ 1 → ¬ R (T^[d] x) x := by
  rintro ⟨x, hx, hd⟩
  exact hd 1 le_rfl le_rfl (hR x (by simpa using hx 0 (Nat.zero_le _)))

/-! ### On the small set `{0, 1, 2, 3}`, (H$_D$) holds vacuously -/

lemma T_le_two {z : ℕ} (hz : z ≤ 2) : T z ≤ 2 := by
  interval_cases z <;> simp [T]

lemma T_iter_le_two (s : ℕ) : ∀ z, z ≤ 2 → T^[s] z ≤ 2 := by
  induction s with
  | zero => intro z hz; simpa using hz
  | succ s ih => intro z hz; rw [Function.iterate_succ_apply]; exact ih _ (T_le_two hz)

/-- The orbit of 3 is 3, 5, 8, 4, 2, 1, 2, … and does not return to 3. -/
lemma T_iter_three_ne {s : ℕ} (hs : 1 ≤ s) : T^[s] 3 ≠ 3 := by
  rcases (show s = 1 ∨ s = 2 ∨ s = 3 ∨ 4 ≤ s by omega) with rfl | rfl | rfl | h
  · simp [T]
  · simp [T]
  · simp [T]
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 4 := ⟨s - 4, by omega⟩
    rw [Function.iterate_add_apply]
    have h4 : T^[4] 3 = 2 := by simp [T]
    rw [h4]
    have := T_iter_le_two t 2 le_rfl
    omega

lemma HD_small (R : ℕ → ℕ → Prop) : HD {n | n < 4} R := by
  intro z s hz hs hsD h2
  simp only [Set.mem_ofPred_eq] at hz hsD
  have h3 : T^[s] z = 3 := by omega
  rcases (show z ≤ 2 ∨ z = 3 by omega) with hz2 | rfl
  · have := T_iter_le_two s z hz2; omega
  · exact absurd h3 (T_iter_three_ne hs)

lemma typeT0_small : TypeT0 {n | n < 4} 2 := by
  rintro L p ⟨hL, -, hw⟩
  obtain ⟨hs, -, hsD, -⟩ := hw 0 (by omega)
  exact hsD (by simpa using hs)

lemma typeT1_small : TypeT1 {n | n < 4} 2 := fun L p hc => absurd hc (typeT0_small L p)

lemma classUnion_univ (c : ℕ) : ClassUnion Set.univ c := fun n => by simp

lemma classUnion_empty (c : ℕ) : ClassUnion (∅ : Set ℕ) c := fun _ => by simp

lemma typeT0_univ (c : ℕ) : TypeT0 Set.univ c := by
  rintro L p ⟨hL, -, hw⟩
  exact (hw 0 (by omega)).2.2.1 (Set.mem_univ _)

lemma typeT1_univ (c : ℕ) : TypeT1 Set.univ c := fun L p hc => absurd hc (typeT0_univ c L p)

lemma containsClass_univ (c d0 : ℕ) : ContainsClass Set.univ c d0 := fun _ => Set.mem_univ _

/-- The union of the even numbers and the class `3 mod 4` (the example for `q4evenBdd` and `thm0`). -/
def DEN : Set ℕ := {n | n % 2 = 0 ∨ n % 2 ^ 2 = 2 ^ 2 - 1}

lemma DEN_classUnion : ClassUnion DEN 2 := by
  intro n
  have h2c : 2 ∣ 2 ^ 2 := dvd_pow_self 2 (by omega)
  simp only [DEN, Set.mem_ofPred_eq, Nat.mod_mod_of_dvd n h2c, Nat.mod_mod]

lemma DEN_T0 : TypeT0 DEN 2 := typeT0_evens_neg (by omega)

lemma DEN_class : ContainsClass DEN 2 (2 ^ 2 - 1) := by
  intro m
  simp only [DEN, Set.mem_ofPred_eq]
  right
  omega

lemma DEN_even : ∀ n, n % 2 = 0 → n ∈ DEN := fun _ h => Or.inl h

/-- For type T0, the vertex 0 (the self-loop `T 0 = 0`) lies in `D`. In particular `D` is nonempty. -/
lemma typeT0_zero_mem {D : Set ℕ} {c : ℕ} (h0 : TypeT0 D c) : 0 ∈ D := by
  by_contra h
  refine h0 1 (fun _ => 0) ⟨le_rfl, rfl, fun i _ => ⟨by positivity, by positivity, h, h, ?_⟩⟩
  simp [T]

/-- For type T1 (`c ≥ 1`), the vertex `2^c - 1` (odd; an expanding self-loop of `T`) lies in `D`. In particular `D` is nonempty. -/
lemma typeT1_top_mem {D : Set ℕ} {c : ℕ} (hc : 1 ≤ c) (h1 : TypeT1 D c) : 2 ^ c - 1 ∈ D := by
  by_contra h
  have hpos : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ (c - 1) = a := ⟨_, rfl⟩
  have hca : 2 ^ c = 2 * a := by
    rw [← ha, ← pow_succ']; congr 1; omega
  have ha1 : 1 ≤ a := by rw [← ha]; exact Nat.one_le_two_pow
  have hedge : OutEdge D c (2 ^ c - 1) (2 ^ c - 1) := by
    refine ⟨by omega, by omega, h, h, ?_⟩
    rw [hca, ha]
    have hT : T (2 * a - 1) = 3 * a - 1 := by
      unfold T
      split_ifs with hpar <;> omega
    rw [hT]
    have e1 : 3 * a - 1 = (a - 1) + a * 2 := by omega
    have e2 : 2 * a - 1 = (a - 1) + a * 1 := by omega
    rw [e1, e2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  have hcyc : OutCycle D c 1 (fun _ => 2 ^ c - 1) := ⟨le_rfl, rfl, fun i _ => hedge⟩
  have hcon := h1 1 _ hcyc
  have hodd : oddCount 1 (fun _ => 2 ^ c - 1) = 1 := by
    unfold oddCount
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, -⟩; omega
    · rintro rfl; refine ⟨by omega, ?_⟩; omega
  unfold Contracting at hcon
  rw [hodd] at hcon
  norm_num at hcon

/-- `D = ℕ` from `ClassUnion D 0` and nonemptiness. -/
lemma classUnion_zero {D : Set ℕ} (hper : ClassUnion D 0) (hne : D.Nonempty) : D = Set.univ := by
  obtain ⟨n0, hn0⟩ := hne
  have h0 : 0 ∈ D := by
    have := (hper n0).mp hn0
    rwa [pow_zero, Nat.mod_one] at this
  ext n
  simp only [Set.mem_univ, iff_true]
  exact (hper n).mpr (by rwa [pow_zero, Nat.mod_one])


lemma typeT1_empty0 : TypeT1 (∅ : Set ℕ) 0 := by
  rintro L p ⟨hL, -, hw⟩
  have hall : ∀ i, i < L → p i = 0 := fun i hi => by
    have := (hw i hi).1
    rw [pow_zero] at this
    omega
  have h0 : oddCount L p = 0 := by
    unfold oddCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi
    rw [hall i (Finset.mem_range.mp hi)]
    simp
  unfold Contracting
  rw [h0, pow_zero]
  exact Nat.one_lt_two_pow (by omega)

lemma HD_empty (R : ℕ → ℕ → Prop) : HD (∅ : Set ℕ) R := fun z _ hz => by simp at hz

lemma DescRet_empty (R : ℕ → ℕ → Prop) : DescRet (∅ : Set ℕ) R := fun n hn => by simp at hn

lemma HD_full (D : Set ℕ) : HD D (fun _ _ => True) := fun _ _ _ _ _ _ => trivial

lemma DescRet_full (D : Set ℕ) : DescRet D (fun _ _ => True) := fun _ _ _ _ _ => trivial

lemma three_not_pow2 : ¬ ∃ e, 3 = 2 ^ e := by
  rintro ⟨e, he⟩
  rcases e with _ | e
  · simp at he
  · rw [pow_succ] at he
    omega

def evens : Set ℕ := {n | n % 2 = 0}
def odds : Set ℕ := {n | n % 2 = 1}

lemma evens_classUnion : ClassUnion evens 1 := fun n => by simp [evens]
lemma odds_classUnion : ClassUnion odds 1 := fun n => by simp [odds]
lemma evens_class : ContainsClass evens 1 0 := fun m => by simp [evens]

/-! ## 1. Non-vacuity: simultaneous satisfaction of the hypotheses other than the negated ones

The least-significant-digit example is the order `<` (`ltDFA`, `Collatz.Buchi.lt_relRecognized`, every base `k ≥ 2`); the most-significant-digit example is
the comparison of numbers of digits `lenRel k` (`TopShort.lenDFA`). Both are transitive and well-founded, and neither is the empty relation. -/

/-- `thm0_stmt` (type T0): base 2, `<`, `D = 2ℕ ∪ (3 + 4ℕ)`, `c = 2`. -/
theorem thm0_hyps : 2 ≤ 2 ∧ RelRecognizedBy 2 (· < ·) ltDFA ∧ (∀ x y z : ℕ, x < y → y < z → x < z) ∧
    WellFounded (· < · : ℕ → ℕ → Prop) ∧ 1 ≤ 2 ∧ ClassUnion DEN 2 ∧ DEN.Nonempty ∧ TypeT0 DEN 2 :=
  ⟨le_rfl, lt_relRecognized le_rfl, lt_trans', wellFounded_lt, by norm_num, DEN_classUnion,
    ⟨0, Or.inl rfl⟩, DEN_T0⟩

/-- `thm1_stmt`: base 3, `<`, `D = 2ℕ` (the class `0 + 2ℕ`). -/
theorem thm1_hyps : 3 ≤ 3 ∧ 3 % 2 = 1 ∧ RelRecognizedBy 3 (· < ·) ltDFA ∧
    (∀ x y z : ℕ, x < y → y < z → x < z) ∧ WellFounded (· < · : ℕ → ℕ → Prop) ∧
    1 ≤ 1 ∧ 0 < 2 ^ 1 ∧ ContainsClass evens 1 0 :=
  ⟨le_rfl, rfl, lt_relRecognized (by norm_num), lt_trans', wellFounded_lt, le_rfl, by norm_num,
    evens_class⟩

/-- `thm2_stmt`: base `6 = 2·3`, `<`, `D = 2ℕ` (type T2, not T1; `evens_T2`). -/
theorem thm2_hyps : 1 ≤ 1 ∧ 3 ≤ 3 ∧ 3 % 2 = 1 ∧ 6 = 2 ^ 1 * 3 ∧ RelRecognizedBy 6 (· < ·) ltDFA ∧
    (∀ x y z : ℕ, x < y → y < z → x < z) ∧ WellFounded (· < · : ℕ → ℕ → Prop) ∧
    1 ≤ 1 ∧ ClassUnion evens 1 ∧ evens.Nonempty ∧ TypeT012 evens 1 ∧ ¬ TypeT1 evens 1 :=
  ⟨le_rfl, le_rfl, rfl, rfl, lt_relRecognized (by norm_num), lt_trans', wellFounded_lt, le_rfl,
    evens_classUnion, ⟨0, rfl⟩, Or.inr ⟨evens_T2.1, evens_T2.2.1⟩, evens_T2.2.2⟩

/-- `thm3_stmt`: base `2^1`, `<`, `D = 2ℕ + 1` (type T1). -/
theorem thm3_hyps : 1 ≤ 1 ∧ RelRecognizedBy (2 ^ 1) (· < ·) ltDFA ∧
    (∀ x y z : ℕ, x < y → y < z → x < z) ∧ WellFounded (· < · : ℕ → ℕ → Prop) ∧
    1 ≤ 1 ∧ ClassUnion odds 1 ∧ odds.Nonempty ∧ TypeT1 odds 1 :=
  ⟨le_rfl, lt_relRecognized (by norm_num), lt_trans', wellFounded_lt, le_rfl, odds_classUnion,
    ⟨1, rfl⟩, typeT1_of_odd (fun _ h => h)⟩

/-- `q4evenBdd_stmt` (the part of the even-numbers result for bases `2^e`): base 2, `<`, `D = 2ℕ ∪ (3 + 4ℕ)`, `c = 2`. -/
theorem q4evenBdd_hyps : 2 ≤ 2 ∧ RelRecognizedBy 2 (· < ·) ltDFA ∧
    (∀ x y z : ℕ, x < y → y < z → x < z) ∧ WellFounded (· < · : ℕ → ℕ → Prop) ∧
    (∀ n, n % 2 = 0 → n ∈ DEN) ∧ ContainsClass DEN 2 (2 ^ 2 - 1) :=
  ⟨le_rfl, lt_relRecognized le_rfl, lt_trans', wellFounded_lt, DEN_even, DEN_class⟩

/-- `q4even_stmt` (the strong form): base 3, `<`, `D = 2ℕ`. -/
theorem q4even_hyps : 2 ≤ 3 ∧ (¬ ∃ e, 3 = 2 ^ e) ∧ RelRecognizedBy 3 (· < ·) ltDFA ∧
    (∀ x y z : ℕ, x < y → y < z → x < z) ∧ WellFounded (· < · : ℕ → ℕ → Prop) ∧
    (∀ n, n % 2 = 0 → n ∈ evens) :=
  ⟨by norm_num, three_not_pow2, lt_relRecognized (by norm_num), lt_trans', wellFounded_lt,
    fun _ h => h⟩

/-- `q4even_paper_stmt` (the original statement): base 3, `<`, `D = ℕ` (automatic). -/
theorem q4even_paper_hyps : 2 ≤ 3 ∧ (¬ ∃ e, 3 = 2 ^ e) ∧ RelRecognizedBy 3 (· < ·) ltDFA ∧
    (∀ x y z : ℕ, x < y → y < z → x < z) ∧ WellFounded (· < · : ℕ → ℕ → Prop) ∧
    SetAutomatic.{0} 3 Set.univ ∧ (∀ n, n % 2 = 0 → n ∈ (Set.univ : Set ℕ)) :=
  ⟨by norm_num, three_not_pow2, lt_relRecognized (by norm_num), lt_trans', wellFounded_lt,
    univ_auto 3, fun _ _ => Set.mem_univ _⟩

/-- `wtop_stmt`: base 2, `lenRel 2` (most-significant-digit alignment). `B` and `r ≥ 1` are arbitrary. -/
theorem wtop_hyps : 2 ≤ 2 ∧ TopShort.RelRecognizedTop 2 (lenRel 2) TopShort.lenDFA ∧
    (∀ x y z, lenRel 2 x y → lenRel 2 y z → lenRel 2 x z) ∧ WellFounded (lenRel 2) ∧ 1 ≤ 1 :=
  ⟨le_rfl, lenRel_recTop 2, lenRel_trans 2, lenRel_wf 2, le_rfl⟩

/-- `btop_stmt`: base 2, `lenRel 2`, `D = 2ℕ + 1`, `c = 1`. -/
theorem btop_hyps : 2 ≤ 2 ∧ TopShort.RelRecognizedTop 2 (lenRel 2) TopShort.lenDFA ∧
    (∀ x y z, lenRel 2 x y → lenRel 2 y z → lenRel 2 x z) ∧ WellFounded (lenRel 2) ∧
    ClassUnion odds 1 ∧ (∀ n, n % 2 = 1 → n ∈ odds) :=
  ⟨le_rfl, lenRel_recTop 2, lenRel_trans 2, lenRel_wf 2, odds_classUnion, fun _ h => h⟩

/-- `btopGen_stmt`: base 2, `lenRel 2`, `D = 2ℕ` (the class `0 + 2ℕ`). Transitivity is not among the hypotheses. -/
theorem btopGen_hyps : 2 ≤ 2 ∧ TopShort.RelRecognizedTop 2 (lenRel 2) TopShort.lenDFA ∧
    WellFounded (lenRel 2) ∧ ContainsClass evens 1 0 :=
  ⟨le_rfl, lenRel_recTop 2, lenRel_wf 2, evens_class⟩

/-- `q4evenTop_stmt` (the widened form): base 2, `lenRel 2`, `D = 2ℕ`. -/
theorem q4evenTop_hyps : 2 ≤ 2 ∧ TopShort.RelRecognizedTop 2 (lenRel 2) TopShort.lenDFA ∧
    (∀ x y z, lenRel 2 x y → lenRel 2 y z → lenRel 2 x z) ∧ WellFounded (lenRel 2) ∧
    (∀ n, n % 2 = 0 → n ∈ evens) :=
  ⟨le_rfl, lenRel_recTop 2, lenRel_trans 2, lenRel_wf 2, fun _ h => h⟩

/-- `q4evenTop_paper_stmt` (the restricted form: bases that are not powers of 2, automatic `D`): base 3, `lenRel 3`, `D = ℕ` (automatic). -/
theorem q4evenTop_paper_hyps : 2 ≤ 3 ∧ (¬ ∃ e, 3 = 2 ^ e) ∧
    TopShort.RelRecognizedTop 3 (lenRel 3) TopShort.lenDFA ∧
    (∀ x y z, lenRel 3 x y → lenRel 3 y z → lenRel 3 x z) ∧ WellFounded (lenRel 3) ∧
    SetAutomatic.{0} 3 Set.univ ∧ (∀ n, n % 2 = 0 → n ∈ (Set.univ : Set ℕ)) :=
  ⟨by norm_num, three_not_pow2, lenRel_recTop 3, lenRel_trans 3, lenRel_wf 3, univ_auto 3,
    fun _ _ => Set.mem_univ _⟩

/-! ## 1'. The conclusion does not follow trivially from the remaining hypotheses

(a) **Dropping well-foundedness**: the full relation `fun _ _ => True` is recognized in every base `k` with both alignments, is transitive, and
satisfies (H$_D$) and descent along `T_D` for every `D` (`HD_full`, `DescRet_full`). The conclusion of `wtop_stmt` also breaks.
(b) **Dropping the hypotheses on `D`**: for `{0,1,2,3}` (of types T0 and T1 with `c = 2`; neither a union of classes nor
containing a class) and for the empty set, (H$_D$) and the descent hold vacuously (`HD_small`, `HD_empty`, `DescRet_empty`).
(c) **Dropping automaticity, `2 ≤ k`, or transitivity**: if the Collatz conjecture is true, the transitive closure `TG` of `R_T` is transitive and well-founded,
and satisfies (H$_D$) and the descent for `D = ℕ` (which satisfies every hypothesis on `D`). `TG` is recognized in base 0 (`base0_rec`).
`R_T` itself is recognized in every base `k ≥ 2` with both alignments (`orderRecLow`, `orderRecTop` in `R3/F34`),
and satisfies the descent (only transitivity is missing). -/

/-- (a) Counterexample material for the least-significant-digit theorems without well-foundedness (`thm0_stmt`, `thm1_stmt`–`thm3_stmt`, the even-numbers result). -/
theorem needs_wf_low (k : ℕ) (D : Set ℕ) :
    RelRecognizedBy k (fun _ _ => True) (fullDFA (ℕ × ℕ)) ∧
      (∀ x y z : ℕ, (fun _ _ : ℕ => True) x y → (fun _ _ : ℕ => True) y z →
        (fun _ _ : ℕ => True) x z) ∧
      HD D (fun _ _ => True) ∧ DescRet D (fun _ _ => True) :=
  ⟨full_rec k, full_trans, HD_full D, DescRet_full D⟩

/-- (a) Counterexample material for the most-significant-digit theorems without well-foundedness. The conclusion of `wtop_stmt` also breaks. -/
theorem needs_wf_top (k : ℕ) (D : Set ℕ) :
    TopShort.RelRecognizedTop k (fun _ _ => True) (fullDFA (Option ℕ × Option ℕ)) ∧
      HD D (fun _ _ => True) ∧ DescRet D (fun _ _ => True) ∧
      ∀ B r, 1 ≤ r → ¬ ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧
        ∀ d, 1 ≤ d → d ≤ r → ¬ (fun _ _ : ℕ => True) (T^[d] x) x :=
  ⟨full_recTop k, HD_full D, DescRet_full D, fun _ r hr ⟨_, _, hd⟩ => hd r hr le_rfl trivial⟩

/-- (a) in the form of `thm1_stmt`: the statement without well-foundedness is false. -/
theorem thm1_noWF_false : ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, 3 ≤ k → k % 2 = 1 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) →
      ∀ {D : Set ℕ} {c d0 : ℕ}, 1 ≤ c → d0 < 2 ^ c → ContainsClass D c d0 → ¬ HD D R :=
  fun h => h (k := 3) le_rfl rfl (full_rec 3) full_trans (c := 1) (d0 := 0) le_rfl (by norm_num)
    evens_class (HD_full _)

/-- (a) in the form of `btopGen_stmt`: the statement without well-foundedness is false (transitivity is not among its hypotheses in the first place). -/
theorem btopGen_noWF_false : ¬ ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      ∀ {D : Set ℕ} {c d0 : ℕ}, ContainsClass D c d0 → ¬ HD D R :=
  fun h => h (k := 2) le_rfl (full_recTop 2) evens_class (HD_full _)

/-- (b) Without the hypotheses on `D` (union of classes, containing a class), (H$_D$) holds for `D = {0,1,2,3}`, `c = 2` (nonempty, of types T0 and T1).
So these hypotheses cannot be dropped from the statements `thm0_stmt`, `thm1_stmt`–`thm3_stmt`, `btopGen_stmt`. -/
theorem needs_D_small (R : ℕ → ℕ → Prop) :
    ({n | n < 4} : Set ℕ).Nonempty ∧ TypeT0 {n | n < 4} 2 ∧ TypeT1 {n | n < 4} 2 ∧
      TypeT012 {n | n < 4} 2 ∧ HD {n | n < 4} R ∧ ¬ ClassUnion {n | n < 4} 2 := by
  refine ⟨⟨0, by simp⟩, typeT0_small, typeT1_small, Or.inl typeT1_small, HD_small R, ?_⟩
  intro h
  have := (h 4).mpr (by simp)
  simp at this

/-- (b) Without `D ⊇ odd numbers` or `D ⊇ even numbers`, the descent holds vacuously for `D = ∅` (a union of classes, automatic). -/
theorem needs_D_empty (R : ℕ → ℕ → Prop) (k c : ℕ) :
    ClassUnion (∅ : Set ℕ) c ∧ SetAutomatic.{0} k (∅ : Set ℕ) ∧ DescRet (∅ : Set ℕ) R ∧
      HD (∅ : Set ℕ) R :=
  ⟨classUnion_empty c, empty_auto k, DescRet_empty R, HD_empty R⟩

/-- Dropping both `1 ≤ c` and "nonempty" from `thm3_stmt` makes it false: `D = ∅`, `c = 0` is a union of classes of type T1, and (H$_D$) holds vacuously. -/
theorem thm3_drop_both_false : ¬ ∀ {τ : Type} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, ClassUnion D c → TypeT1 D c → ¬ HD D R :=
  fun h => h (e := 1) le_rfl (lt_relRecognized (by norm_num)) lt_trans' wellFounded_lt
    (classUnion_empty 0) typeT1_empty0 (HD_empty _)

/-- Likewise, dropping both `1 ≤ c` and "nonempty" from `thm2_stmt` makes it false (`D = ∅`, `c = 0` is of type T1, hence of one of the types T0–T2). -/
theorem thm2_drop_both_false : ¬ ∀ {τ : Type} [Fintype τ] {k e k' : ℕ}, 1 ≤ e → 3 ≤ k' →
    k' % 2 = 1 → k = 2 ^ e * k' →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, ClassUnion D c → TypeT012 D c → ¬ HD D R :=
  fun h => h (e := 1) (k' := 3) le_rfl le_rfl rfl rfl (lt_relRecognized (by norm_num : 2 ≤ 6))
    lt_trans' wellFounded_lt (classUnion_empty 0) (Or.inl typeT1_empty0) (HD_empty _)

/-- (c) If the Collatz conjecture is true, `TG` (the transitive closure of `R_T`) is transitive and well-founded, satisfies (H$_D$) and the descent for `D = ℕ`,
breaks the conclusion of `wtop_stmt` (`B = 2`, `r = 1`), and is recognized in base 0 with both alignments. Hence the statements without automaticity or `2 ≤ k`
imply the negation of the conjecture (these hypotheses cannot be dropped, provided the conjecture is true). -/
theorem needs_auto_of_collatz (h : CollatzConj) :
    (∀ x y z, TG x y → TG y z → TG x z) ∧ WellFounded TG ∧ HD Set.univ TG ∧
      DescRet Set.univ TG ∧
      (¬ ∃ x, (∀ i, i ≤ 1 → 2 < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ 1 → ¬ TG (T^[d] x) x) ∧
      RelRecognizedBy 0 TG (base0DFA TG) ∧ TopShort.RelRecognizedTop 0 TG (base0TopDFA TG) :=
  ⟨TG_trans, TG_wf h, HD_univ_TG, descRet_univ_TG,
    wtop_concl_fails (fun _ hx => Relation.TransGen.single ⟨hx, rfl⟩), base0_rec TG,
    base0_recTop TG⟩

/-- (c) If the Collatz conjecture is true, `R_T` is well-founded, is recognized in every base `k ≥ 2` with both alignments, satisfies the descent for `D = ℕ`,
and breaks the conclusion of `wtop_stmt`. Hence the statements `btop_stmt`, `q4even_stmt`, `q4evenTop_stmt`,
`q4evenBdd_stmt`, and `wtop_stmt` without transitivity imply the negation of the conjecture. -/
theorem needs_trans_of_collatz (h : CollatzConj) :
    WellFounded RT ∧ DescRet Set.univ RT ∧
      (¬ ∃ x, (∀ i, i ≤ 1 → 2 < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ 1 → ¬ RT (T^[d] x) x) ∧
      (∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ), RelRecognizedBy k RT N) ∧
      (∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (A : DFA (Option ℕ × Option ℕ) σ),
        TopShort.RelRecognizedTop k RT A) :=
  ⟨orderWF.mpr h, descRet_univ_RT, wtop_concl_fails (fun _ hx => ⟨hx, rfl⟩), orderRecLow,
    orderRecTop⟩

/-- `D = ℕ` satisfies the hypotheses on `D` of all main theorems (the `D` of (c)). -/
theorem univ_D_hyps (c d0 : ℕ) : ClassUnion Set.univ c ∧ (Set.univ : Set ℕ).Nonempty ∧
    TypeT0 Set.univ c ∧ TypeT1 Set.univ c ∧ TypeT012 Set.univ c ∧ ContainsClass Set.univ c d0 ∧
    (∀ n, n % 2 = 0 → n ∈ (Set.univ : Set ℕ)) ∧ (∀ n, n % 2 = 1 → n ∈ (Set.univ : Set ℕ)) ∧
    (∀ k, SetAutomatic.{0} k Set.univ) :=
  ⟨classUnion_univ c, ⟨0, trivial⟩, typeT0_univ c, typeT1_univ c, Or.inl (typeT1_univ c),
    containsClass_univ c d0, fun _ _ => trivial, fun _ _ => trivial, univ_auto⟩


/-! ## 2. Controls: the statements with `T` replaced by a map `f`

`T` enters the statements only through the return time `AutoWFAcc.IsReturn`, `DescRet`, `HD`, the edges `OutEdge` of the outer graph (and the walks, cycles,
reachability, and types T0–T2 built from them), and `T^[i]` in `wtop_stmt`. `oddCount`, `Expanding`, `Contracting` do not depend on `T`.
Here they are rewritten with `f` as a parameter, and `*_stmt ↔ *_for T` is shown by unfolding the definitions (`Iff.rfl`). -/

def IsReturnF (f : ℕ → ℕ) (D : Set ℕ) (n j : ℕ) : Prop :=
  1 ≤ j ∧ f^[j] n ∈ D ∧ ∀ i, 1 ≤ i → i < j → f^[i] n ∉ D

def DescRetF (f : ℕ → ℕ) (D : Set ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ n, n ∈ D → 2 < n → ∀ j, IsReturnF f D n j → R (f^[j] n) n

def HDF (f : ℕ → ℕ) (D : Set ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ z s, z ∈ D → 1 ≤ s → f^[s] z ∈ D → 2 < f^[s] z → R (f^[s] z) z

def OutEdgeF (f : ℕ → ℕ) (D : Set ℕ) (c s u : ℕ) : Prop :=
  s < 2 ^ c ∧ u < 2 ^ c ∧ s ∉ D ∧ u ∉ D ∧ f s % 2 ^ (c - 1) = u % 2 ^ (c - 1)

def OutWalkF (f : ℕ → ℕ) (D : Set ℕ) (c L : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ i, i < L → OutEdgeF f D c (p i) (p (i + 1))

def OutCycleF (f : ℕ → ℕ) (D : Set ℕ) (c L : ℕ) (p : ℕ → ℕ) : Prop :=
  1 ≤ L ∧ p L = p 0 ∧ OutWalkF f D c L p

def OutReachF (f : ℕ → ℕ) (D : Set ℕ) (c : ℕ) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (OutEdgeF f D c)

def TypeT0F (f : ℕ → ℕ) (D : Set ℕ) (c : ℕ) : Prop := ∀ L p, ¬ OutCycleF f D c L p

def TypeT1F (f : ℕ → ℕ) (D : Set ℕ) (c : ℕ) : Prop :=
  ∀ L p, OutCycleF f D c L p → Contracting L p

def TypeT2aF (f : ℕ → ℕ) (D : Set ℕ) (c : ℕ) : Prop :=
  ∀ L p L' p', OutCycleF f D c L p → Expanding L p → OutCycleF f D c L' p' → Contracting L' p' →
    ¬ OutReachF f D c (p 0) (p' 0) ∧ ¬ OutReachF f D c (p' 0) (p 0)

def TypeT2bF (f : ℕ → ℕ) (D : Set ℕ) (c : ℕ) : Prop :=
  ∀ L p, OutCycleF f D c L p → Expanding L p →
    ∀ i, i < L → ∀ u, OutEdgeF f D c (p i) u → OutReachF f D c u (p 0) → u = p (i + 1)

def TypeT012F (f : ℕ → ℕ) (D : Set ℕ) (c : ℕ) : Prop :=
  TypeT1F f D c ∨ (TypeT2aF f D c ∧ TypeT2bF f D c)

def thm1_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, 3 ≤ k → k % 2 = 1 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, 1 ≤ c → d0 < 2 ^ c → ContainsClass D c d0 → ¬ HDF f D R

def thm2_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k e k' : ℕ}, 1 ≤ e → 3 ≤ k' → k' % 2 = 1 → k = 2 ^ e * k' →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, 1 ≤ c → ClassUnion D c → D.Nonempty → TypeT012F f D c → ¬ HDF f D R

def thm3_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, 1 ≤ c → ClassUnion D c → D.Nonempty → TypeT1F f D c → ¬ HDF f D R

def thm0_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, 1 ≤ c → ClassUnion D c → D.Nonempty → TypeT0F f D c → ¬ HDF f D R

def q4evenBdd_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, (∀ n, n % 2 = 0 → n ∈ D) → ContainsClass D c (2 ^ c - 1) →
        ¬ DescRetF f D R

def q4even_paper_for.{w, w'} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, 2 ≤ k → (¬ ∃ e, k = 2 ^ e) →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ}, SetAutomatic.{w'} k D → (∀ n, n % 2 = 0 → n ∈ D) → ¬ DescRetF f D R

def q4even_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, 2 ≤ k → (¬ ∃ e, k = 2 ^ e) →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ}, (∀ n, n % 2 = 0 → n ∈ D) → ¬ DescRetF f D R

def wtop_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type w} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ (B r : ℕ), 1 ≤ r → ∃ x, (∀ i, i ≤ r → B < f^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (f^[d] x) x

def btop_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type w} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, ClassUnion D c → (∀ n, n % 2 = 1 → n ∈ D) → ¬ DescRetF f D R

def btopGen_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type w} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, ContainsClass D c d0 → ¬ HDF f D R

def q4evenTop_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type w} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ}, (∀ n, n % 2 = 0 → n ∈ D) → ¬ DescRetF f D R

def q4evenTop_paper_for.{w, w'} (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type w} [Fintype σ] {k : ℕ}, 2 ≤ k → (¬ ∃ e, k = 2 ^ e) →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ}, SetAutomatic.{w'} k D → (∀ n, n % 2 = 0 → n ∈ D) → ¬ DescRetF f D R

theorem thm0_iff : thm0_stmt.{u} ↔ thm0_for.{u} T := Iff.rfl
theorem thm1_iff : thm1_stmt.{u} ↔ thm1_for.{u} T := Iff.rfl
theorem thm2_iff : thm2_stmt.{u} ↔ thm2_for.{u} T := Iff.rfl
theorem thm3_iff : thm3_stmt.{u} ↔ thm3_for.{u} T := Iff.rfl
theorem q4even_iff : q4even_stmt.{u} ↔ q4even_for.{u} T := Iff.rfl
theorem q4even_paper_iff : q4even_paper_stmt.{u, v} ↔ q4even_paper_for.{u, v} T := Iff.rfl
theorem q4evenBdd_iff : q4evenBdd_stmt.{u} ↔ q4evenBdd_for.{u} T := Iff.rfl
theorem wtop_iff : wtop_stmt.{u} ↔ wtop_for.{u} T := Iff.rfl
theorem btop_iff : btop_stmt.{u} ↔ btop_for.{u} T := Iff.rfl
theorem btopGen_iff : btopGen_stmt.{u} ↔ btopGen_for.{u} T := Iff.rfl
theorem q4evenTop_iff : q4evenTop_stmt.{u} ↔ q4evenTop_for.{u} T := Iff.rfl
theorem q4evenTop_paper_iff : q4evenTop_paper_stmt.{u, v} ↔ q4evenTop_paper_for.{u, v} T := Iff.rfl

/-! ### Negation for maps with a rank

For the least-significant-digit statements: `f(n) = ⌊n/2⌋` and the order `<` (`ltDFA`, recognized in every base `k ≥ 2`). For the most-significant-digit
statements: `f(n) = ⌊n/b⌋` and the comparison of numbers of digits `lenRel b` (`b = 2`; `b = 3` for bases not powers of 2). Both are transitive and well-founded,
and descend at every step along the orbits of `f`. `D = ℕ` satisfies every hypothesis on `D` (T0–T2 hold vacuously: there are no outer vertices). -/

lemma half_iter_le (s z : ℕ) : (· / 2)^[s] z ≤ z := by
  induction s with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply']; exact (Nat.div_le_self _ _).trans ih

lemma half_iter_lt {s z : ℕ} (hs : 1 ≤ s) (hpos : 0 < (· / 2)^[s] z) : (· / 2)^[s] z < z := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [Function.iterate_succ_apply] at hpos ⊢
  have h1 := half_iter_le t (z / 2)
  omega

lemma len_div {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (Nat.digits b (n / b)).length = (Nat.digits b n).length - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_def' (by omega) hn]
    simp

lemma len_div_iter {b : ℕ} (hb : 2 ≤ b) (s z : ℕ) :
    (Nat.digits b ((· / b)^[s] z)).length = (Nat.digits b z).length - s := by
  induction s with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply', len_div hb, ih]; omega

lemma HDF_half (D : Set ℕ) : HDF (· / 2) D (· < ·) :=
  fun _ _ _ hs _ h2 => half_iter_lt hs (by omega)

lemma HDF_len {b : ℕ} (hb : 2 ≤ b) (D : Set ℕ) : HDF (· / b) D (lenRel b) := by
  intro z s _ hs _ h2
  unfold lenRel
  rw [len_div_iter hb]
  have : (Nat.digits b ((· / b)^[s] z)).length ≠ 0 := by
    rw [ne_eq, List.length_eq_zero_iff, Nat.digits_eq_nil_iff_eq_zero]
    omega
  rw [len_div_iter hb] at this
  omega

lemma isReturnF_univ {f : ℕ → ℕ} {n j : ℕ} (h : IsReturnF f Set.univ n j) : j = 1 := by
  obtain ⟨h1, -, hmin⟩ := h
  by_contra hne
  exact hmin 1 le_rfl (by omega) (Set.mem_univ _)

lemma DescRetF_univ {f : ℕ → ℕ} {R : ℕ → ℕ → Prop} (hd : ∀ n, 2 < n → R (f n) n) :
    DescRetF f Set.univ R := by
  intro n _ hn j hj
  rw [isReturnF_univ hj]
  exact hd n hn

lemma typeT0F_univ (f : ℕ → ℕ) (c : ℕ) : TypeT0F f Set.univ c := by
  rintro L p ⟨hL, -, hw⟩
  exact (hw 0 (by omega)).2.2.1 (Set.mem_univ _)

lemma typeT1F_univ (f : ℕ → ℕ) (c : ℕ) : TypeT1F f Set.univ c :=
  fun L p hc => absurd hc (typeT0F_univ f c L p)

lemma half_desc : ∀ n, 2 < n → (fun y x : ℕ => y < x) ((· / 2) n) n := fun n _ => by
  show n / 2 < n
  omega

lemma len_desc {b : ℕ} (hb : 2 ≤ b) : ∀ n, 2 < n → lenRel b ((· / b) n) n := fun n hn => by
  show (Nat.digits b (n / b)).length < (Nat.digits b n).length
  rw [len_div hb]
  have : (Nat.digits b n).length ≠ 0 := by
    rw [ne_eq, List.length_eq_zero_iff, Nat.digits_eq_nil_iff_eq_zero]
    omega
  omega

theorem thm0_contrast : ¬ thm0_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (lt_relRecognized le_rfl) lt_trans' wellFounded_lt (D := Set.univ) (c := 1)
    le_rfl (classUnion_univ 1) ⟨0, trivial⟩ (typeT0F_univ _ 1) (HDF_half _)

theorem thm1_contrast : ¬ thm1_for.{0} (· / 2) := fun h =>
  h (k := 3) le_rfl rfl (lt_relRecognized (by norm_num)) lt_trans' wellFounded_lt
    (D := Set.univ) (c := 1) (d0 := 0) le_rfl (by norm_num) (containsClass_univ 1 0) (HDF_half _)

theorem thm2_contrast : ¬ thm2_for.{0} (· / 2) := fun h =>
  h (e := 1) (k' := 3) le_rfl le_rfl rfl rfl (lt_relRecognized (by norm_num : 2 ≤ 6)) lt_trans'
    wellFounded_lt (D := Set.univ) (c := 1) le_rfl (classUnion_univ 1) ⟨0, trivial⟩
    (Or.inl (typeT1F_univ _ 1)) (HDF_half _)

theorem thm3_contrast : ¬ thm3_for.{0} (· / 2) := fun h =>
  h (e := 1) le_rfl (lt_relRecognized (by norm_num)) lt_trans' wellFounded_lt (D := Set.univ)
    (c := 1) le_rfl (classUnion_univ 1) ⟨0, trivial⟩ (typeT1F_univ _ 1) (HDF_half _)

theorem q4evenBdd_contrast : ¬ q4evenBdd_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (lt_relRecognized le_rfl) lt_trans' wellFounded_lt (D := Set.univ) (c := 1)
    (fun _ _ => trivial) (containsClass_univ 1 _) (DescRetF_univ half_desc)

theorem q4even_contrast : ¬ q4even_for.{0} (· / 2) := fun h =>
  h (k := 3) (by norm_num) three_not_pow2 (lt_relRecognized (by norm_num)) lt_trans'
    wellFounded_lt (D := Set.univ) (fun _ _ => trivial) (DescRetF_univ half_desc)

theorem q4even_paper_contrast : ¬ q4even_paper_for.{0, 0} (· / 2) := fun h =>
  h (k := 3) (by norm_num) three_not_pow2 (lt_relRecognized (by norm_num)) lt_trans'
    wellFounded_lt (D := Set.univ) (univ_auto 3) (fun _ _ => trivial) (DescRetF_univ half_desc)

theorem wtop_contrast : ¬ wtop_for.{0} (· / 2) := by
  intro h
  obtain ⟨x, hx, hd⟩ := h (k := 2) le_rfl (lenRel_recTop 2) (lenRel_trans 2) (lenRel_wf 2) 2 1 le_rfl
  have hx0 : 2 < x := by simpa using hx 0 (Nat.zero_le _)
  exact hd 1 le_rfl le_rfl (by simpa using len_desc (le_refl 2) x hx0)

theorem btop_contrast : ¬ btop_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (lenRel_recTop 2) (lenRel_trans 2) (lenRel_wf 2) (D := Set.univ) (c := 1)
    (classUnion_univ 1) (fun _ _ => trivial) (DescRetF_univ (len_desc le_rfl))

theorem btopGen_contrast : ¬ btopGen_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (lenRel_recTop 2) (lenRel_wf 2) (D := Set.univ) (c := 1) (d0 := 0)
    (containsClass_univ 1 0) (HDF_len le_rfl _)

theorem q4evenTop_contrast : ¬ q4evenTop_for.{0} (· / 2) := fun h =>
  h (k := 2) le_rfl (lenRel_recTop 2) (lenRel_trans 2) (lenRel_wf 2) (D := Set.univ)
    (fun _ _ => trivial) (DescRetF_univ (len_desc le_rfl))

theorem q4evenTop_paper_contrast : ¬ q4evenTop_paper_for.{0, 0} (· / 3) := fun h =>
  h (k := 3) (by norm_num) three_not_pow2 (lenRel_recTop 3) (lenRel_trans 3) (lenRel_wf 3)
    (D := Set.univ) (univ_auto 3) (fun _ _ => trivial) (DescRetF_univ (len_desc (by norm_num)))

/-! ## 3. Forms without the unused hypotheses (`*_wide`)

`thm0_stmt`: "nonempty" follows from type T0 (`typeT0_zero_mem`); `1 ≤ c`: if `c = 0` then `D = ℕ`, which reduces to `c = 1`.
`thm1_stmt`: `1 ≤ c` and `d0 < 2^c` can be dropped by replacing `c` with `c + d0 + 1` (hypotheses of the same form as in `btopGen_stmt`).
`thm2_stmt`, `thm3_stmt`: `1 ≤ c` can be dropped (if `c = 0` then `D = ℕ`). For `thm3_stmt`, "nonempty" can be dropped instead (`typeT1_top_mem`), but
not both (`thm3_drop_both_false`; for `thm2_stmt`, `thm2_drop_both_false`). `wtop_stmt`: `1 ≤ r` can be dropped (`r = 0` is
trivial). `btop_stmt`: the union of classes can be dropped (from `btopGen_stmt` and the chain, as noted in `Statements.lean`). -/

theorem thm0_wide {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ClassUnion D c) (h0 : TypeT0 D c) : ¬ HD D R := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hD := classUnion_zero hper ⟨0, typeT0_zero_mem h0⟩
    subst hD
    exact thm0 hk hN htrans hwf (c := 1) le_rfl (classUnion_univ 1) ⟨0, trivial⟩ (typeT0_univ 1)
  · exact thm0 hk hN htrans hwf hc hper ⟨0, typeT0_zero_mem h0⟩ h0

theorem thm1_wide {τ : Type u} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hko : k % 2 = 1)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c d0 : ℕ} (hD : ContainsClass D c d0) : ¬ HD D R := by
  have hlt : d0 < 2 ^ (c + d0 + 1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine thm1 hk3 hko hN htrans hwf (c := c + d0 + 1) (d0 := d0) (by omega) hlt (fun m => ?_)
  have := hD (2 ^ (d0 + 1) * m)
  rwa [show 2 ^ c * (2 ^ (d0 + 1) * m) = 2 ^ (c + d0 + 1) * m by ring] at this

theorem thm2_wide {τ : Type u} [Fintype τ] {k e k' : ℕ} (he : 1 ≤ e) (hk' : 3 ≤ k')
    (hko : k' % 2 = 1) (hkk : k = 2 ^ e * k')
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ClassUnion D c) (hne : D.Nonempty) (hT : TypeT012 D c) :
    ¬ HD D R := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hD := classUnion_zero hper hne
    subst hD
    exact thm2 he hk' hko hkk hN htrans hwf (c := 1) le_rfl (classUnion_univ 1) ⟨0, trivial⟩
      (Or.inl (typeT1_univ 1))
  · exact thm2 he hk' hko hkk hN htrans hwf hc hper hne hT

theorem thm3_wide_c {τ : Type u} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ClassUnion D c) (hne : D.Nonempty) (h1 : TypeT1 D c) :
    ¬ HD D R := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hD := classUnion_zero hper hne
    subst hD
    exact thm3 he hN htrans hwf (c := 1) le_rfl (classUnion_univ 1) ⟨0, trivial⟩ (typeT1_univ 1)
  · exact thm3 he hN htrans hwf hc hper hne h1

theorem thm3_wide_ne {τ : Type u} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hc : 1 ≤ c) (hper : ClassUnion D c) (h1 : TypeT1 D c) : ¬ HD D R :=
  thm3 he hN htrans hwf hc hper ⟨_, typeT1_top_mem hc h1⟩ h1

theorem wtop_wide {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ} (hA : TopShort.RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (B r : ℕ) :
    ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨B + 1, fun i hi => ?_, fun d h1 h2 => by omega⟩
    rw [show i = 0 by omega]
    simp
  · exact wtop hk hA htrans hwf B r hr

theorem btop_wide {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ} (hA : TopShort.RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} (hodd : ∀ n, n % 2 = 1 → n ∈ D) : ¬ DescRet D R := fun hdesc =>
  btopGen hk hA hwf (c := 1) (d0 := 1) (fun m => hodd _ (by omega)) (descHD D R htrans hdesc)

/-! Axiom checks -/
#print axioms base0_rec
#print axioms base0_recTop
#print axioms HD_small
#print axioms typeT1_top_mem
#print axioms needs_auto_of_collatz
#print axioms needs_trans_of_collatz
#print axioms thm1_noWF_false
#print axioms btopGen_noWF_false
#print axioms thm3_drop_both_false
#print axioms thm2_drop_both_false
#print axioms btopGen_iff
#print axioms thm2_iff
#print axioms thm2_contrast
#print axioms wtop_contrast
#print axioms btopGen_contrast
#print axioms q4evenTop_paper_contrast
#print axioms thm1_wide
#print axioms thm0_wide
#print axioms thm2_wide
#print axioms thm3_wide_c
#print axioms thm3_wide_ne
#print axioms wtop_wide
#print axioms btop_wide

end Collatz.Buchi.R3.F56.Sanity
