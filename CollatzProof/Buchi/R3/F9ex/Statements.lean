import CollatzProof.Buchi.Order
import CollatzProof.Buchi.TopShort

/-!
# Examples: even for transitive well-founded relations, the classes for least-significant-digit and leading-digit alignment differ (statements)

Source: examples (i′) and (ii′) of the written proof. Only the examples are formalized in Lean;
the equivalence direction (the shift lemma) is out of scope.

Attribution: the shift lemma is classical for words (Elgot–Mezei 1965; Frougny–Sakarovitch 1993, Corollary 3.4).
For base 2, the direction "recognized with least-significant-digit alignment only" is in Theorems 6 and 7 of Mangano (2026)
(with a different relation). The other bases and the reverse direction transfer the classical prefix/suffix separation to numbers. Not claimed as ours.

The proofs are in `…/F9ex/Main.lean`.

Notation: `R y x` means `y ≺ x`. The number of base-`k` digits is `(Nat.digits k n).length` (`0` has `0` digits).

* Least-significant-digit alignment (the definition of automatic relations in the accompanying paper; the least significant digits are aligned and the shorter one is padded with 0) is
  `Collatz.Buchi.RelRecognizedBy k R N` (`Buchi/Order.lean`; the pair word is `encPair`, the letters are `ℕ × ℕ`).
* Leading-digit alignment (the definition in the accompanying paper; the most significant digits are aligned and the shorter one is padded at the bottom with the blank $\square$) is
  `Collatz.Buchi.TopShort.RelRecognizedTop k R A` (`Buchi/TopShort.lean`; the pair word is `TopShort.encTop`,
  $\square$ is `none`, the letters are `Option ℕ × Option ℕ`).
* Transitivity and well-foundedness are written as in the statement `prop632_stmt` (`R3/C/Statements.lean`).
* "Not recognized" is the negation for every finite state type `σ : Type u` (any universe) and every DFA on it.
  The "4 states" of (i′) in the paper are expressed by taking the state type to be `Fin 4`. `Fin 4` is also used for (ii′) (the paper does not give
  the number of states for (ii′); 4 is the number of states of a DFA for the paper's language).
* Bases: as in the paper, **every base `k ≥ 2`** (bases that are not powers of 2 as well as bases `2^e`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F9ex

open Collatz.Buchi


/-! ## The relations of the written proof -/

/-- Example **(ii′)** of the written proof: $y\prec x\iff$ $\ell(y)<\ell(x)$, $x\equiv y\pmod{k^{\ell(y)}}$, and
all digits of $x$ at positions $\ge\ell(y)$ lie in $\{0,1\}$. -/
def relII (k : ℕ) (y x : ℕ) : Prop :=
  (Nat.digits k y).length < (Nat.digits k x).length ∧
    x ≡ y [MOD k ^ (Nat.digits k y).length] ∧
    ∀ d ∈ (Nat.digits k x).drop (Nat.digits k y).length, d = 0 ∨ d = 1

/-- Example **(i′)** of the written proof: $R_1=\{(y,k^jy)\mid j\ge1,\ y\ge1\}$. -/
def relI (k : ℕ) (y x : ℕ) : Prop :=
  ∃ j, 1 ≤ j ∧ 1 ≤ y ∧ x = k ^ j * y

/-! ## Statements -/

/-- **Example (ii′)** (statement in the written proof): "transitive; well-founded (the length decreases); $k$-automatic;
not recognized with leading-digit alignment." (Hypothesis: base $k\ge2$.) Here "$k$-automatic" is written as "recognized with least-significant-digit
alignment by a DFA with 4 states (`Fin 4`)"; the written proof's (ii′) gives no number of states, so this is literally stronger, but true (a DFA with 4 states for the written proof's language), not a weakening. -/
def exII_stmt.{v} : Prop :=
  ∀ {k : ℕ}, 2 ≤ k →
    (∀ x y z, relII k x y → relII k y z → relII k x z) ∧ WellFounded (relII k) ∧
    (∃ N : DFA (ℕ × ℕ) (Fin 4), RelRecognizedBy k (relII k) N) ∧
    ∀ {σ : Type v} [Fintype σ] (A : DFA (Option ℕ × Option ℕ) σ),
      ¬ TopShort.RelRecognizedTop k (relII k) A

/-- **Example (i′)** (statement in the written proof): "transitive; well-founded ($y\prec x\Rightarrow y<x$); recognized with leading-digit alignment
(4 states); not $k$-automatic (not recognized with least-significant-digit alignment)." (Hypothesis: base $k\ge2$.) -/
def exI_stmt.{v} : Prop :=
  ∀ {k : ℕ}, 2 ≤ k →
    (∀ x y z, relI k x y → relI k y z → relI k x z) ∧ WellFounded (relI k) ∧
    (∃ A : DFA (Option ℕ × Option ℕ) (Fin 4), TopShort.RelRecognizedTop k (relI k) A) ∧
    ∀ {τ : Type v} [Fintype τ] (N : DFA (ℕ × ℕ) τ), ¬ RelRecognizedBy k (relI k) N

/-- **The examples (least-significant-digit alignment only)**: for every base $k\ge2$ there is a relation that is transitive, well-founded,
recognized with least-significant-digit alignment (by a DFA with 4 states), and not recognized with leading-digit alignment by any finite DFA
((ii′) of the written proof). The 4 states are not in the written proof's statement of (ii′); 4 is the number of states of a DFA for the written proof's language. -/
def f9LowNotTop_stmt.{v} : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∃ R : ℕ → ℕ → Prop,
    (∀ x y z, R x y → R y z → R x z) ∧ WellFounded R ∧
    (∃ N : DFA (ℕ × ℕ) (Fin 4), RelRecognizedBy k R N) ∧
    ∀ {σ : Type v} [Fintype σ] (A : DFA (Option ℕ × Option ℕ) σ), ¬ TopShort.RelRecognizedTop k R A

/-- **The examples (the reverse direction)**: for every base $k\ge2$ there is a relation that is transitive, well-founded, recognized with leading-digit alignment (by a DFA with 4 states),
and not recognized with least-significant-digit alignment by any finite DFA ((i′) of the written proof). -/
def f9TopNotLow_stmt.{v} : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∃ R : ℕ → ℕ → Prop,
    (∀ x y z, R x y → R y z → R x z) ∧ WellFounded R ∧
    (∃ A : DFA (Option ℕ × Option ℕ) (Fin 4), TopShort.RelRecognizedTop k R A) ∧
    ∀ {τ : Type v} [Fintype τ] (N : DFA (ℕ × ℕ) τ), ¬ RelRecognizedBy k R N

end Collatz.Buchi.R3.F9ex
