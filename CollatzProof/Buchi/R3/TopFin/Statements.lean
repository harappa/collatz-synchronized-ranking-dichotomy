import CollatzProof.Buchi.TopShort

/-!
# Statements of the pumping lemma, the digit bound and the proposition on finite lower sets (leading-digit alignment, all lower sets finite)

All three statements are equivalent to those of Section 6 of the second revision of the paper.

The statements there are the pumping lemma for the padded part (root entry `paper_top_top_pumping`), the
digit bound below a finite lower set (`paper_top_top_fibre_digit_length_bound`) and the proposition on finite lower sets (`paper_top_top_finite_lower_sets`).
The proofs are in `R3/TopFin/Pump.lean` (the pumping lemma and the digit bound) and `R3/TopFin/Main.lean` (the proposition).

**A component separate from the Lean route of the per-step descent proposition (leading-digit alignment).** That proposition's Lean proof
(transitive, **well-founded** relations; `C.prop632` of `R3/C` (`r3_C_prop632` in `R3/Paper.lean`), the existing `TopShort.prop_top`) is a short route via "good points" and minimal elements,
using none of the three results here. The proposition here does not assume well-foundedness; instead every lower set $\downarrow x$ is assumed finite (nor
irreflexivity: loops $x \prec x$ are allowed). In Section 6 of the second revision of the paper it was a component of part (i) of the proof of the per-step descent proposition.

Notation: `R y x` is `y ≺ x`. `T` is `Collatz.Buchi.T` (`LemmaB.lean`, `T 0 = 0`). Leading-digit alignment (as defined in the second revision of the paper) uses
the existing `TopShort.encTop` and `TopShort.RelRecognizedTop` (the blank $\square$ is `none`, letters are `Option ℕ × Option ℕ`) as
they are, without redefining them. Mathlib's `DFA` reads words from the head, so words of leading-digit alignment are read **from the leading digit** (as in the
second revision's "reads from the leading digit"; the $N$ of the pumping lemma and of the digit bound is the number of states in this direction). "An automaton with `N`
states" in the second revision of the paper is `Fintype.card σ`. $\mathrm{len}(n)$ is `(Nat.digits k n).length`, and $\downarrow x = \{y \mid y \prec x\}$ is `{y | R y x}`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.TopFin

open Collatz.Buchi

universe u

/-- **The pumping lemma for the padded part** (complete: (a)(b)(c)). Statement in the second revision of the paper: "Let $k\ge2$, let $\mathcal A$ be a deterministic
finite automaton with $N$ states over $(\mathbb N\cup\{\square\})\times(\mathbb N\cup\{\square\})$, and let
$X,Y\in\mathbb N$ satisfy $\langle X,Y\rangle^{\uparrow}_k\in L(\mathcal A)$ and
$\mathrm{len}(X)>\mathrm{len}(Y)+N$. Then there are a sequence $(X_t)_{t\in\mathbb N}$ of natural numbers and
integers $\beta\ge1$ and $p$ with $1\le p\le N$ such that
(a) $\langle X_t,Y\rangle^{\uparrow}_k\in L(\mathcal A)$ and $X_{t+1}=X_t+\beta k^{pt}$ for every $t\in\mathbb N$;
(b) $X_0=X$ and $\mathrm{len}(X_t)=\mathrm{len}(X)+pt$ for every $t\in\mathbb N$;
(c) $k^{\,\mathrm{len}(X)-\mathrm{len}(Y)-N+1}$ divides $\beta$."

Differences from the second revision of the paper: the integers $\beta \ge 1$ and $p \ge 1$ are written as natural numbers (the same, since they are positive). The exponent of (c) is
written with natural-number subtraction as `len X - len Y - N + 1`, but under the hypothesis `len Y + N < len X` no truncation occurs. Every base `k ≥ 2`. -/
def topPump_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ (A : DFA (Option ℕ × Option ℕ) σ) (X Y : ℕ), TopShort.encTop k X Y ∈ A.accepts →
      (Nat.digits k Y).length + Fintype.card σ < (Nat.digits k X).length →
        ∃ (f : ℕ → ℕ) (β p : ℕ), 1 ≤ β ∧ 1 ≤ p ∧ p ≤ Fintype.card σ ∧
          (∀ t, TopShort.encTop k (f t) Y ∈ A.accepts ∧ f (t + 1) = f t + β * k ^ (p * t)) ∧
          f 0 = X ∧ (∀ t, (Nat.digits k (f t)).length = (Nat.digits k X).length + p * t) ∧
          k ^ ((Nat.digits k X).length - (Nat.digits k Y).length - Fintype.card σ + 1) ∣ β

/-- **The digit bound below a finite lower set** (complete, including the latter half, the bound on values). Statement in the second revision of the paper: "Let $k\ge2$, let $\prec$ be a
relation on $\mathbb N$ recognized in base $k$ with leading-digit alignment by an automaton $\mathcal A$ with $N$ states, and let
$x\in\mathbb N$ be such that $\downarrow x$ is finite. Then every $y\prec x$ satisfies
$\mathrm{len}(y)\le\mathrm{len}(x)+N$, and hence $y<k^N(kx+1)$."

Transitivity, irreflexivity and well-foundedness are not assumed (nor are they in the second revision of the paper). Every base `k ≥ 2`. -/
def topLen_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      ∀ x, {y | R y x}.Finite → ∀ y, R y x →
        (Nat.digits k y).length ≤ (Nat.digits k x).length + Fintype.card σ ∧
          y < k ^ Fintype.card σ * (k * x + 1)

/-- **The proposition on finite lower sets** (complete). Statement in the second revision of the paper: "Let $k\ge2$, and let $\prec$ be a relation on $\mathbb N$ that is
recognized in base $k$ with leading-digit alignment by a deterministic finite automaton, is transitive, and has a finite
lower set $\downarrow x$ for every $x\in\mathbb N$. Then it is not true that $T(n)\prec n$ for every $n>2$."

All assumptions: base `k ≥ 2` (**every base `k ≥ 2`**: both bases that are not powers of 2 and bases `2^e`, with no case split on the base), leading-digit
alignment (as defined in the second revision of the paper; the existing `TopShort.RelRecognizedTop`), a deterministic machine with finitely many states (`Fintype σ`), **transitive**,
**the lower set `{y | R y x}` finite for every `x`**. **Neither irreflexivity nor well-foundedness is assumed** (loops `R x x` are allowed).
The conclusion is the negation of **per-step** descent (`R (T n) n` for every `n > 2`), with no waiting.

**This is a component separate from the Lean route of the proposition on per-step descent with leading-digit alignment (`C.prop632` of `R3/C` (`r3_C_prop632` in `R3/Paper.lean`), the existing
`TopShort.prop_top`).** That route assumes well-foundedness; this one assumes finiteness of lower sets instead. Relations with loops and finite lower sets
(for example `len y ≤ len x`; `lenLe_hyps` of `R3/TopFin/Sanity.lean`) do not satisfy the hypotheses of that route. -/
def topFin_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ},
      TopShort.RelRecognizedTop k R A → (∀ x y z, R x y → R y z → R x z) →
        (∀ x, {y | R y x}.Finite) →
          ¬ ∀ n, 2 < n → R (T n) n

end Collatz.Buchi.R3.TopFin
