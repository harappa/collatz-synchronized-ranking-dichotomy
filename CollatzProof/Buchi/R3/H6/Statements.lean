/-
The Lean statements of the Zeckendorf corollaries `za_stmt` and `za_msb_stmt`.

`za_stmt` concerns machines reading from the least significant digit, and `za_msb_stmt` machines reading from
the most significant digit.
No proofs are written here.
The proofs are in the files `U_*.lean`.

Orientation (the same as the existing `RelRecognizedBy`): in Lean, `R y x` means "`y ≺ x`". `T` is `Collatz.Buchi.T`.
Transitivity is `∀ x y z, R x y → R y z → R x z`, and well-foundedness is `WellFounded R` (irreflexivity is not assumed). Every step, no waiting.

**The definition of Zeckendorf-automaticity (defined here) and the differences from the written proof**
* Words: `List ℕ`, least significant digit first; the weight of position `i` is `fib (i + 2)` (the $\mathrm{zv}$ of the written proof).
* `zd n`: the Zeckendorf word of `n` (valid, empty or ending in 1, with value `n`). The greedy construction in the existence step of the written proof
  (`Nat.greatestFib`) is written as a structural recursion on the fuel `n` (so that values can be checked with `decide`). That it agrees with
  the $\mathrm{zd}$ of the written proof (which is unique) is the content of the lemmas `zd_valid`, `zv_zd`, `zd_last` in `U_ZW.lean`.
* The pair word `encPairZ y x`: length `max |zd y| |zd x|`, the shorter padded with 0 at the top (least-significant-digit alignment, as in the written proof).
* **Before (written proof)**: the letters of the DFA are $\{0,1\}^2$. **After (Lean)**: the letters are `ℕ × ℕ` (`DFA (ℕ × ℕ) τ`).
  **Reason**: to have the same type as the existing `RelRecognizedBy`, `pump_region`, `interH`, `padTo`, and reuse them.
  **Equivalence**: the condition `RelRecognizedByZ` concerns only pair words (letters in $\{0,1\}^2$), so a DFA over $\{0,1\}^2$ extends to a DFA
  going to a dead state on other letters, and conversely a DFA over `ℕ × ℕ` restricts to $\{0,1\}^2$ (the number of states grows by at most 1).
  The strength of the statements is unchanged (not proved in Lean).
* As in the written proof, the condition concerns only pair words (other words may be accepted).

This file has neither `sorry` nor new axioms. It contains only definitions, statements (`*_stmt`), and `example`s calibrating the definitions.
-/
import CollatzProof.Buchi.LemmaB
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Computability.DFA

set_option autoImplicit false

namespace Collatz.Buchi.R3.H6

open Collatz.Buchi

universe u

/-! ## Zeckendorf words -/

/-- The value of a word starting at position `k`: `zvFrom k w = ∑ i, w_i fib (k + i + 2)`. -/
def zvFrom : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, d :: w => d * Nat.fib (k + 2) + zvFrom (k + 1) w

/-- The $\mathrm{zv}(w) = \sum_i w_iF_{i+2}$ of the written proof (least significant digit first). -/
def zv (w : List ℕ) : ℕ := zvFrom 0 w

/-- The greedy construction (with fuel): if `n ≠ 0`, let `G = greatestFib n` (`fib G ≤ n < fib (G+1)`),
pad the word of `n - fib G` with 0 up to length `G - 2`, and put 1 at the top (the existence step of the written proof). -/
def zdAux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then []
    else padTo (Nat.greatestFib n - 2) (zdAux fuel (n - Nat.fib (Nat.greatestFib n))) ++ [1]

/-- The $\mathrm{zd}(n)$ of the written proof: the Zeckendorf word of `n` (least significant digit first, empty or ending in 1). -/
def zd (n : ℕ) : List ℕ := zdAux n n

/-- The $\mathrm{len}(n)$ of the written proof. -/
def zlen (n : ℕ) : ℕ := (zd n).length

/-- The pair word $\langle y, x\rangle$ of the written proof (least-significant-digit alignment, the shorter one padded with 0 at the top). -/
def encPairZ (y x : ℕ) : List (ℕ × ℕ) :=
  List.zip (padTo (max (zd y).length (zd x).length) (zd y))
    (padTo (max (zd y).length (zd x).length) (zd x))

/-- "Zeckendorf-automatic" in the written proof (a DFA reading from the least significant digit; the condition concerns only pair words). -/
def RelRecognizedByZ {τ : Type*} (R : ℕ → ℕ → Prop) (N : DFA (ℕ × ℕ) τ) : Prop :=
  ∀ y x, encPairZ y x ∈ N.accepts ↔ R y x

/-- The "DFA reading from the most significant digit" of the corollary `za_msb_stmt`: it reads the pair word reversed. -/
def RelRecognizedByZMsb {τ : Type*} (R : ℕ → ℕ → Prop) (N : DFA (ℕ × ℕ) τ) : Prop :=
  ∀ y x, (encPairZ y x).reverse ∈ N.accepts ↔ R y x

/-! ## Statements -/

/-- **The corollary `za_stmt`**:
"Let $\prec$ be a relation on $\mathbb N$ that is (i) Zeckendorf-automatic (least-significant-digit-aligned pair words, a DFA reading from the least
significant digit, with $N$ states), (ii) transitive, and (iii) well-founded. Then 'for every $n > 2$, $T(n) \prec n$' (every step, no waiting) fails."
Irreflexivity is not assumed. The numeration system is Zeckendorf only (general Parry numbers and bases $2^e$ are outside this statement). -/
def za_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedByZ R N →
    (∀ x y z, R x y → R y z → R x z) → WellFounded R → ¬ ∀ n, 2 < n → R (T n) n

/-- **The corollary `za_msb_stmt`**: (i) of `za_stmt` replaced by "a DFA reading from the most significant digit" (reading the pair word reversed).
The conclusion is the same. -/
def za_msb_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedByZMsb R N →
    (∀ x y z, R x y → R y z → R x z) → WellFounded R → ¬ ∀ n, 2 < n → R (T n) n

/-! ## Calibration of the definitions (`decide`) -/

example : zd 0 = [] ∧ zd 1 = [1] ∧ zd 2 = [0, 1] ∧ zd 3 = [0, 0, 1] ∧ zd 4 = [1, 0, 1] ∧
    zd 5 = [0, 0, 0, 1] ∧ zd 6 = [1, 0, 0, 1] ∧ zd 7 = [0, 1, 0, 1] ∧ zd 12 = [1, 0, 1, 0, 1] := by
  decide

example : zv [1, 0, 1, 0, 1] = 12 ∧ zv (zd 20) = 20 ∧ zv (zd 33) = 33 ∧ zlen 33 = 7 := by decide

/-- Pair words: $\langle 4, 1\rangle$ has left track `101` and right track `100`. -/
example : encPairZ 4 1 = [(1, 1), (0, 0), (1, 0)] ∧ encPairZ 1 4 = [(1, 1), (0, 0), (0, 1)] ∧
    encPairZ 0 0 = [] := by decide

/-- The hypotheses can be satisfied simultaneously (the empty relation is Zeckendorf-automatic, transitive, and well-founded). Hence `za_stmt` is
a meaningful claim: "there is no descent at every step". -/
example : RelRecognizedByZ (fun _ _ => False) (⟨fun _ _ => (), (), ∅⟩ : DFA (ℕ × ℕ) Unit) ∧
    (∀ x y z : ℕ, (fun _ _ => False) x y → (fun _ _ => False) y z → (fun _ _ : ℕ => False) x z) ∧
    WellFounded (fun _ _ : ℕ => False) := by
  refine ⟨fun y x => ?_, fun _ _ _ h _ => h, ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩⟩
  simp [DFA.mem_accepts]

end Collatz.Buchi.R3.H6
