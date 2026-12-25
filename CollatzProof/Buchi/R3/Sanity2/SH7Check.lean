/-
SH7: an independent check of the statements of H7 (`CollatzProof/Buchi/R3/H7/Statements.lean`).
No `sorry`, no new axioms, no `native_decide`.
-/
import CollatzProof.Buchi.R3.H7.Statements

/-! # Statement check SH7 (H7)

A sanity check of the statements of `R3/H7`.
Its declarations are in the namespace `Collatz.Buchi.R3.Sanity2` (except the auxiliaries of H1, H3).
These are finite checks and counterexamples, not a proof of the main theorem. -/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Sanity2.SH7

open Collatz.Buchi Collatz.Buchi.R3.F12 Collatz.Buchi.R3.H7

/-! ## 1. `*_base NotPowTwo` is definitionally equal to the statements of `F12` (`=` by `rfl`, stronger than `Iff`) -/

example : thm2sharp_base.{0} NotPowTwo = thm2sharp_stmt.{0} := rfl
example : cor2sharp_base.{0} NotPowTwo = cor2sharp_stmt.{0} := rfl
example : thm3k_base.{0} NotPowTwo = thm3k_stmt.{0} := rfl
example : cor3k_disj_base.{0} NotPowTwo = cor3k_disj_stmt.{0} := rfl
example : cor3k_auto_base.{0} NotPowTwo = cor3k_auto_stmt.{0} := rfl
example : cor3k_each_base.{0} NotPowTwo = cor3k_each_stmt.{0} := rfl
example : cor3k_Mfull_base.{0} NotPowTwo = cor3k_Mfull_stmt.{0} := rfl
example : cor3k_Mfull_each_base.{0} NotPowTwo = cor3k_Mfull_each_stmt.{0} := rfl
example : thmA_base.{0} NotPowTwo = thmA_nonpow2_stmt.{0} := rfl
-- Also in universe 1
example : thm2sharp_base.{1} NotPowTwo = thm2sharp_stmt.{1} := rfl
example : thm3k_base.{1} NotPowTwo = thm3k_stmt.{1} := rfl

/-! ## 2. The predicates on bases: `PowTwoBase` is exactly $2^e$ with $e \ge 1$, and the two predicates split `2 ≤ k` -/

example : PowTwoBase 2 := ⟨1, le_rfl, rfl⟩          -- includes e = 1 (base 2)
example : ¬ PowTwoBase 1 := by
  rintro ⟨e, he, h⟩
  have : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  omega
example : ¬ PowTwoBase 0 := by
  rintro ⟨e, -, h⟩
  exact absurd h.symm (by positivity)

theorem powTwoBase_iff (k : ℕ) : PowTwoBase k ↔ 2 ≤ k ∧ ∃ e, k = 2 ^ e := by
  constructor
  · intro h; exact ⟨h.two_le, by obtain ⟨e, -, he⟩ := h; exact ⟨e, he⟩⟩
  · rintro ⟨hk, e, rfl⟩
    refine ⟨e, ?_, rfl⟩
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0; simp at hk
    · exact h0

/-- The split: `2 ≤ k` ⇔ (not a power of 2 ∨ $2^e$, $e\ge1$), and the two cases are disjoint. -/
theorem split_bases (k : ℕ) :
    (2 ≤ k ↔ NotPowTwo k ∨ PowTwoBase k) ∧ ¬ (NotPowTwo k ∧ PowTwoBase k) := by
  refine ⟨⟨notPowTwo_or_powTwoBase, ?_⟩, fun ⟨h1, h2⟩ => not_powTwoBase_of_notPowTwo h1 h2⟩
  rintro (h | h)
  · exact h.1
  · exact h.two_le

/-- `*_all_stmt` is exactly the form with the predicate on bases `2 ≤ k` (unfolding of the abbreviation). -/
example : thm2sharp_all_stmt.{0} = thm2sharp_base.{0} (fun k => 2 ≤ k) := rfl
example : thm3k_all_stmt.{0} = thm3k_base.{0} (fun k => 2 ≤ k) := rfl
example : cor3k_Mfull_each_all_stmt.{0} = cor3k_Mfull_each_base.{0} (fun k => 2 ≤ k) := rfl

/-! ## 3. Examples meeting the hypotheses together in the bases $2^e$ (in particular base 2) -/

/-- The machine with the components swapped. -/
def swapDFA {τ : Type*} (N : DFA (ℕ × ℕ) τ) : DFA (ℕ × ℕ) τ where
  step s a := N.step s a.swap
  start := N.start
  accept := N.accept

lemma swapDFA_evalFrom {τ : Type*} (N : DFA (ℕ × ℕ) τ) :
    ∀ (w : List (ℕ × ℕ)) (s : τ), (swapDFA N).evalFrom s w = N.evalFrom s (w.map Prod.swap) := by
  intro w
  induction w with
  | nil => intro s; rfl
  | cons a w ih =>
    intro s
    rw [DFA.evalFrom_cons, ih, List.map_cons, DFA.evalFrom_cons]
    rfl

lemma encPair_swap (k y x : ℕ) : (encPair k y x).map Prod.swap = encPair k x y := by
  unfold encPair
  rw [List.zip_swap, max_comm]

lemma swap_recognized {τ : Type*} {k : ℕ} {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedBy k R N) : RelRecognizedBy k (fun y x => R x y) (swapDFA N) := by
  intro y x
  show _ ↔ R x y
  rw [← hN x y, DFA.mem_accepts, DFA.mem_accepts]
  unfold DFA.eval
  rw [swapDFA_evalFrom, encPair_swap]
  rfl

/-- The hypotheses of `thm2sharp_pow2_stmt` (bases $2^e$) can be met by a relation $R$ that is **not well-founded** (`y` above `x`, that is, $>$).
Hence the statement `thm2sharp_pow2_stmt` covers strictly more relations $R$ than `thmA_base` (which assumes well-foundedness). -/
example {k : ℕ} (hk : PowTwoBase k) :
    RelRecognizedBy k (fun y x => x < y) (swapDFA ltDFA) ∧
      (∀ x y z : ℕ, x > y → y > z → x > z) ∧ (∀ x : ℕ, ¬ x > x) ∧
      ¬ WellFounded (fun y x : ℕ => x < y) := by
  refine ⟨swap_recognized (lt_relRecognized hk.two_le), fun _ _ _ h1 h2 => lt_trans h2 h1,
    fun x => lt_irrefl x, fun hwf => ?_⟩
  obtain ⟨m, hm, hmin⟩ := hwf.has_min Set.univ ⟨0, trivial⟩
  exact hmin (m + 1) trivial (Nat.lt_succ_self m)

/-- Likewise with `(· < ·)` (base 2). -/
example : RelRecognizedBy 2 (· < ·) ltDFA ∧ (∀ x y z : ℕ, x < y → y < z → x < z) ∧
    (∀ x : ℕ, ¬ x < x) :=
  ⟨lt_relRecognized le_rfl, fun _ _ _ => lt_trans, fun x => lt_irrefl x⟩

/-- The hypotheses of `thm3k_pow2_stmt` (base 2) can be met (`R` the full relation). Eligible paths exist (`eligible_two_pow`), so
the hypothesis is a nonvacuous constraint. -/
example : RelRecognizedBy 2 (fun _ _ => True) allDFA ∧ Eligible 0 1 (2 ^ 1) 1 := by
  refine ⟨fun y x => by simp [DFA.mem_accepts, allDFA], ?_⟩
  simpa using eligible_two_pow 0 1

/-- The type of the conclusion of `thm2sharp_pow2_stmt`: for $R = (<)$, base 2, $K = 1$, the conclusion is "there is a good $x$ with $T x \ge x$".
Checked with an odd good number ($x = 1$, $B = 0$: $T 1 = 2 \ge 1$, `Fast 1`). -/
example : Good 0 1 ∧ ∀ j, 1 ≤ j → j ≤ 1 → ¬ (T^[j] 1 < 1) := by
  refine ⟨⟨⟨le_rfl, 0, by simp, rfl⟩, by norm_num⟩, fun j h1 h2 => ?_⟩
  have : j = 1 := by omega
  subst this
  decide

/-! ## 4. Replacing the map by $\lfloor n/2 \rfloor$ gives falsity (contrast)

Form the statements with the map `T` made an argument `f`, check by `rfl` that for `f = T` they are definitionally the statements of H7,
and prove the negation for `f = (· / 2)` (for each base $2^e$). -/

def FastF (f : ℕ → ℕ) (x : ℕ) : Prop := 1 ≤ x ∧ ∃ i, i ≤ 2 * ell x ∧ f^[i] x = 1
def GoodF (f : ℕ → ℕ) (B x : ℕ) : Prop := FastF f x ∧ B < x
def EligibleF (f : ℕ → ℕ) (B K x t : ℕ) : Prop := K ≤ t ∧ ∀ i, i ≤ t → GoodF f B (f^[i] x)

def thm2sharpF (P : ℕ → Prop) (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type} [Fintype τ] {k : ℕ}, P k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B K : ℕ, 1 ≤ K → ∃ x, GoodF f B x ∧ ∀ j, 1 ≤ j → j ≤ K → ¬ R (f^[j] x) x

def cor2sharpF (P : ℕ → Prop) (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type} [Fintype τ] {k : ℕ}, P k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B : ℕ, ¬ ∀ n, B < n → R (f n) n

def thm3kF (P : ℕ → Prop) (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type} [Fintype τ] {k : ℕ}, P k → ∀ B K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x t, EligibleF f B K x t → R (f^[t] x) x) →
      ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, GoodF f B (a i)) ∧ ∀ i j, i < j → R (a j) (a i)

example : thm2sharpF PowTwoBase T = thm2sharp_pow2_stmt.{0} := rfl
example : cor2sharpF PowTwoBase T = cor2sharp_pow2_stmt.{0} := rfl
example : thm3kF PowTwoBase T = thm3k_pow2_stmt.{0} := rfl

lemma half_iter_lt {t x : ℕ} (ht : 1 ≤ t) (hx : 1 ≤ x) : (· / 2)^[t] x < x := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp; omega
    · have := ih h0
      show (· / 2)^[t] x / 2 < x
      omega

theorem not_cor2sharpF_half : ¬ cor2sharpF PowTwoBase (· / 2) := by
  intro h
  exact h (τ := Fin 2) ⟨1, le_rfl, rfl⟩ (lt_relRecognized le_rfl) (fun _ _ _ => lt_trans)
    (fun x => lt_irrefl x) 0 (fun n hn => by show n / 2 < n; omega)

theorem not_thm2sharpF_half : ¬ thm2sharpF PowTwoBase (· / 2) := by
  intro h
  obtain ⟨x, ⟨_, hx⟩, hj⟩ := h (τ := Fin 2) ⟨1, le_rfl, rfl⟩ (lt_relRecognized le_rfl)
    (fun _ _ _ => lt_trans) (fun x => lt_irrefl x) 0 1 le_rfl
  exact hj 1 le_rfl le_rfl (half_iter_lt le_rfl (by omega))

theorem not_thm3kF_half : ¬ thm3kF PowTwoBase (· / 2) := by
  intro h
  obtain ⟨a, ha, -, hR⟩ := h (τ := Fin 2) ⟨1, le_rfl, rfl⟩ 0 1 le_rfl (lt_relRecognized le_rfl)
    (fun x t ⟨ht, hg⟩ => half_iter_lt ht (by have := (hg 0 (by omega)).2; simp at this; omega))
  have h1 := hR 0 1 (by norm_num)
  have h2 := ha (show (0 : ℕ) < 1 by norm_num)
  omega

/-! ## 5. With the map kept as $T$, does the statement become false when the predicate on bases is `True` (including $k = 0, 1$)?

For `k = 1`, `Nat.digits 1` degenerates. That `*_base (fun _ => True)` is strictly stronger than the form with `2 ≤ k` is not checked
(the statements assume `2 ≤ k`, so it is not needed). Only monotonicity is checked here. -/
example : thm2sharp_all_stmt.{0} → thm2sharp_pow2_stmt.{0} :=
  thm2sharp_base_mono (fun _ hk => hk.two_le)

end Collatz.Buchi.R3.Sanity2.SH7
