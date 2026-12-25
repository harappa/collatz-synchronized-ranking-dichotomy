import CollatzProof.Buchi.R3.F34.Statements
import CollatzProof.Buchi.R3.F56.Statements

/-!
# Wide-form statements for the accompanying paper, with removable hypotheses removed

The forms with the removable hypotheses removed are placed here as the main statements. The proofs are in `Wide/Main.lean`
(they use `accSeg_noPer`, `windowCh_noR`, `windowChExists_noR`,
`wtop_wide`, `thm0_wide`, `thm1_wide`, `thm2_wide`, `thm3_wide_c` of `R3/F34/Sanity.lean` and `R3/F56/Sanity.lean`). The original statements (`F34.*_stmt`,
`F56.*_stmt`) are not changed. That the original statements follow from the wide forms is `<original>_of_wide` in `Main.lean`.

The docstring of each statement records the difference from the original statement (the removed hypotheses). Apart from the removed hypotheses, each has hypotheses identical word for word
to the original statement: the base `k`, least-significant-digit alignment (`RelRecognizedBy`) or leading-digit alignment (`TopShort.RelRecognizedTop`),
finitely many states (`Fintype`), whether transitivity is assumed, and well-foundedness (`WellFounded R`).

Hypotheses left untouched (kept to match the written statements): `1 ≤ n` of `ab_gen`, and `1 ≤ K` of `F12.thm2sharp_stmt` and `F12.thm3k_stmt`.

Notation: `R y x` means `y ≺ x`. `T` is `Collatz.Buchi.T` (`LemmaB.lean`, `T 0 = 0`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Wide

open Collatz.Buchi

universe u

/-! ## Segment descent (least-significant-digit alignment, every base `k ≥ 2`, no transitivity) -/

/-- **Wide form of `accSeg`**: for every base `k ≥ 2`, if `≺` is recognized by a DFA with finitely many states in base `k` with least-significant-digit alignment, and is
well-founded (transitivity is not assumed), and `D ⊇ odd numbers`, then (Seg$_D$′) fails.

Difference from the original statement `F34.accSeg_stmt`: the periodicity of `D`, `∀ n, n ∈ D ↔ n % 2^c ∈ D` (and the quantification over `c`), is removed.
(Seg$_D$′) is closed downward in `D` (if it holds for some `D ⊇ odd numbers`, it holds for the set of all odd numbers,
`F34.Sanity.segD_odd_of`), so this form is equivalent to the case where `D` is the set of all odd numbers (`accSeg_iff_odd` in
`Main.lean`). Making `D` general does not give a stronger claim than the case of all odd numbers. -/
def accSeg_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R →
      ∀ {D : Set ℕ}, (∀ n, n % 2 = 1 → n ∈ D) → ¬ F34.SegD D R

/-- The form of `accSeg` where `D` is the set of all odd numbers (its equivalence with `accSeg_stmt` is shown in `Main.lean`). -/
def accSegOdd_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ¬ F34.SegD {m | m % 2 = 1} R

/-- **Wide form of `windowCh`**: every base `k ≥ 2`, least-significant-digit alignment, finitely many states, well-founded (no transitivity).
For every `B` and `r`, (Ch$_{r,B}$) fails.

Difference from the original statement `F34.windowCh_stmt`: `1 ≤ r` is removed (for `r = 0`, (Ch$_{0,B}$) is false for every relation:
with `z = B + 1` and `J = 0` there is no `s ≤ J` satisfying `J < s + 0`; `F34.Sanity.not_ch_zero`). -/
def windowCh_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ∀ B r, ¬ F34.Ch R B r

/-- **Wide form of `windowChExists`**: every base `k ≥ 2`, least-significant-digit alignment, finitely many states, well-founded (no transitivity).
For every `B` and `r` there are `J ≥ r` and `z` with `T^m z > B` (`m ≤ J`) and `¬ T^s z ≺ z` for some `J - r < s ≤ J`.

Difference from the original statement `F34.windowChExists_stmt`: `1 ≤ r` is removed (`r = 0` is trivial with `z = B + 1`, `J = 0`). -/
def windowChExists_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ∀ B r,
        ∃ z J, r ≤ J ∧ (∀ m, m ≤ J → B < T^[m] z) ∧ ∀ s, s ≤ J → J < s + r → ¬ R (T^[s] z) z

/-! ## Least-significant-digit alignment, return maps (transitive, well-founded) -/

/-- **Wide form of the T0 form**: every base `k ≥ 2`, least-significant-digit alignment, finitely many states, transitive, well-founded. `D` is a union of classes modulo `2^c`
and is of type T0 (the outside graph has no cycle). Then (H$_D$) fails.

Difference from the original statement `F56.thm0_stmt`: `1 ≤ c` and `D.Nonempty` are removed. Nonemptiness follows from T0
(`0 ∈ D`: `F56.Sanity.typeT0_zero_mem`). If `c = 0`, a nonempty union of classes `D` is all of `ℕ`
(`F56.Sanity.classUnion_zero`), which reduces to the case `c = 1`. -/
def thm0_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, F56.ClassUnion D c → F56.TypeT0 D c → ¬ F56.HD D R

/-- **Wide form of `thm1_stmt`**: odd base `k ≥ 3`, least-significant-digit alignment, finitely many states, transitive, well-founded. `D ⊇ d0 + 2^c ℕ`
(`D` need not be automatic; `c` and `d0` are arbitrary natural numbers). Then (H$_D$) fails.

Difference from the original statement `F56.thm1_stmt`: `1 ≤ c` and `d0 < 2^c` are removed (replacing `c` by `c + d0 + 1` gives
`d0 + 2^{c+d0+1} ℕ ⊆ d0 + 2^c ℕ`, and both hypotheses are satisfied). -/
def thm1_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 3 ≤ k → k % 2 = 1 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, F56.ContainsClass D c d0 → ¬ F56.HD D R

/-- **Wide form of `thm2_stmt`**: `k = 2^e k'` (`e ≥ 1`, `k' ≥ 3` odd), least-significant-digit alignment, finitely many states, transitive, well-founded.
`D` is a nonempty union of classes modulo `2^c` and is of one of the types T0, T1, T2. Then (H$_D$) fails.

Difference from the original statement `F56.thm2_stmt`: `1 ≤ c` is removed (if `c = 0`, then `D = ℕ`). Nonemptiness is kept
(the form with both `1 ≤ c` and nonemptiness removed is false: `F56.Sanity.thm2_drop_both_false`). -/
def thm2_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k e k' : ℕ}, 1 ≤ e → 3 ≤ k' → k' % 2 = 1 → k = 2 ^ e * k' →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, F56.ClassUnion D c → D.Nonempty → F56.TypeT012 D c → ¬ F56.HD D R

/-- **Wide form of `thm3_stmt`**: `k = 2^e` (`e ≥ 1`), least-significant-digit alignment, finitely many states, transitive, well-founded. `D` is a nonempty union of classes
modulo `2^c` and is of type T1. Then (H$_D$) fails.

Difference from the original statement `F56.thm3_stmt`: `1 ≤ c` is removed (if `c = 0`, then `D = ℕ`). Nonemptiness is kept
(the form that instead removes nonemptiness and keeps `1 ≤ c` also holds: `F56.Sanity.thm3_wide_ne`. Both cannot be removed:
`F56.Sanity.thm3_drop_both_false`). -/
def thm3_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, F56.ClassUnion D c → D.Nonempty → F56.TypeT1 D c → ¬ F56.HD D R

/-! ## Leading-digit alignment -/

/-- **Wide form of the theorem `F56.wtop`**: for every base `k ≥ 2`, if the relation is recognized by a DFA with finitely many states with leading-digit alignment (`TopShort.RelRecognizedTop`),
and is transitive and well-founded, then for every `B` and `r` there is `x` with `T^i x > B` (`0 ≤ i ≤ r`) and
`T^d x ⊀ x` for every `1 ≤ d ≤ r`.

Difference from the original statement `F56.wtop_stmt`: `1 ≤ r` is removed (`r = 0` is trivial with `x = B + 1`). -/
def wtop_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ (B r : ℕ), ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x

end Collatz.Buchi.R3.Wide
