import CollatzProof.Buchi.All
import CollatzProof.Buchi.TopShort
import CollatzProof.Buchi.R3.F34.Order

/-!
# Statements of eight results of the accompanying paper that had no Lean theorem in an earlier revision

The paper statements are quoted from the accompanying paper.
Proofs are in `CollatzProof/Buchi/R3/C/Main.lean`. This file contains only the statements (`def …_stmt : Prop`) and the definitions they need.

Notation: `R y x` means `y ≺ x`. `T` is `Collatz.Buchi.T` (`LemmaB.lean`, `T 0 = 0`).
"Automatic in base `k`" means that there is a deterministic finite automaton `N` with finitely many states satisfying
`RelRecognizedBy k R N` (least-significant-digit alignment, minimal padding, `Order.lean`). The paper's "`N` states" is `Fintype.card τ`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.C

open Collatz.Buchi

universe u

/-! ## Lemmas `lem:len-fin` and `lem:T-facts` -/

/-- **Lemma `lem:len-fin`** (in full, including the second half on the bound for the value). Paper statement:
"Let $\prec$ be a relation on $\mathbb N$ recognized in base $k$ by $\mathcal A$, and let $x\in\mathbb N$ be such
that $\downarrow x$ is finite. Then every $y\prec x$ satisfies $\mathrm{len}(y)\le\mathrm{len}(x)+N$, and hence
$y<k^N(kx+1)$." (Standing assumptions of the section: $k\ge2$, and $\mathcal A$ is a deterministic finite automaton with $N$ states over $\mathbb N\times\mathbb N$.) -/
def lem26_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      ∀ x, {y | R y x}.Finite → ∀ y, R y x →
        (Nat.digits k y).length ≤ (Nat.digits k x).length + Fintype.card τ ∧
          y < k ^ Fintype.card τ * (k * x + 1)

/-- **Lemma `lem:T-facts` (b)**. Paper statement: "$T(n)\le2n$ for every $n\in\mathbb N$." -/
def lem27b_stmt : Prop :=
  ∀ n : ℕ, T n ≤ 2 * n

/-- **Lemma `lem:T-facts` (c)** (in full, including the second half after "Consequently"). Paper statement:
"If $z\le2$, then $T^i(z)\le2$ for every $i\in\mathbb N$. Consequently, if $T^i(z)>2$, then $T^m(z)>2$ for every
$m\le i$." -/
def lem27c_stmt : Prop :=
  (∀ z : ℕ, z ≤ 2 → ∀ i, T^[i] z ≤ 2) ∧
    (∀ z i : ℕ, 2 < T^[i] z → ∀ m, m ≤ i → 2 < T^[m] z)

/-! ## Lemma `lem:pow-rank` and Corollary `cor:order-special` (a) -/

/-- **Lemma `lem:pow-rank`** (in full, including the second half on the finiteness of fibres). Paper statement:
"Let $f,\Psi\colon\mathbb N\to\mathbb N$, let $F\subseteq\mathbb N$ be finite, and let $c\ge1$ be such that
(H1) $\Psi(f(n))<\Psi(n)$ for every $n\notin F$, and (H2) $n\le c\,f(n)$ for every $n\in\mathbb N$.
Then $m\le c^{\Psi(m)}\max F$ for every $m\in\mathbb N$. In particular every fibre $\Psi^{-1}(v)$ is finite."
($\max\emptyset=0$.)

Difference from the paper: the finite set $F$ is written as a `Finset ℕ`, and $\max F$ as `F.sup id` (0 if empty). Finite subsets and
`Finset`s correspond one-to-one, so this is equivalent. -/
def lem33_stmt : Prop :=
  ∀ (f Ψ : ℕ → ℕ) (F : Finset ℕ) (c : ℕ), 1 ≤ c →
    (∀ n, n ∉ F → Ψ (f n) < Ψ n) → (∀ n, n ≤ c * f n) →
      (∀ m, m ≤ c ^ Ψ m * F.sup id) ∧ (∀ v, (Ψ ⁻¹' {v}).Finite)

/-- **Corollary `cor:order-special` (a)**. Paper statement: "Let $k\ge2$. (a) ($\Phi$ the identity.) There is no relation
$\prec$ on $\mathbb N$ that is $k$-automatic, irreflexive and transitive, has a finite lower set $\downarrow x$
for every $x\in\mathbb N$, and satisfies $T(n)\prec n$ for every $n>2$."

"There is no automatic relation" is written as "no relation recognized by any automaton `N` satisfies …" (equivalent). -/
def cor38a_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x, ¬ R x x) → (∀ x y z, R x y → R y z → R x z) → (∀ x, {y | R y x}.Finite) →
        ¬ ∀ n, 2 < n → R (T n) n

/-! ## Lemma `lem:acc-syr` -/

/-- **Lemma `lem:acc-syr`** (in full). Paper statement: "Let $n$ be odd and $\nu=\nu_2(3n+1)$. Then $\nu\ge1$ and
$T^i(n)=2^{\nu-i}\,\mathrm{Syr}(n)$ for $1\le i\le\nu$. Hence, for $c=1$ and $D$ the set of odd numbers, $\nu$ is
the return time of $n$ to $D$, and $T_D(n)=T^{\nu}(n)=\mathrm{Syr}(n)$."

$\nu_2$ is `padicValNat 2`, $\mathrm{Syr}$ is `AutoWFAcc.syr`, and "return time" is `AutoWFAcc.IsReturn`.
"the return time" (the unique return time) is written as two statements: that `ν` is a return time, and that every return time
equals `ν`. -/
def lem63_stmt : Prop :=
  ∀ n : ℕ, n % 2 = 1 →
    1 ≤ padicValNat 2 (3 * n + 1) ∧
    (∀ i, 1 ≤ i → i ≤ padicValNat 2 (3 * n + 1) →
      T^[i] n = 2 ^ (padicValNat 2 (3 * n + 1) - i) * AutoWFAcc.syr n) ∧
    AutoWFAcc.IsReturn {m | m % 2 = 1} n (padicValNat 2 (3 * n + 1)) ∧
    (∀ j, AutoWFAcc.IsReturn {m | m % 2 = 1} n j → j = padicValNat 2 (3 * n + 1)) ∧
    T^[padicValNat 2 (3 * n + 1)] n = AutoWFAcc.syr n

/-! ## Proposition `prop:top` -/

/-- **Proposition `prop:top`**. Paper statement: "Let $k\ge2$, and let $\prec$ be a relation on $\mathbb N$ that is
recognized in base $k$ with leading-digit alignment by a deterministic finite automaton, transitive and well-founded. Then
it is not true that $T(n)\prec n$ for every $n>2$."

Leading-digit alignment (definition `def:top`) is `TopShort.encTop` and `TopShort.RelRecognizedTop` (the blank $\square$ is `none`, and
letters are `Option ℕ × Option ℕ`). Every base `k ≥ 2` (bases that are not powers of 2 and bases `2^e` alike). Descent at every step, no waiting. -/
def prop632_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ},
      TopShort.RelRecognizedTop k R A → (∀ x y z, R x y → R y z → R x z) → WellFounded R →
        ¬ ∀ n, 2 < n → R (T n) n

/-! ## Proposition `prop:sharp-h` -/

/-- The map $h$ of Proposition `prop:sharp-h`: $n/2$ on even numbers, $n+1$ on odd numbers. -/
def hMap (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else n + 1

/-- The $\Phi_h$ of Proposition `prop:sharp-h`: $2n$ on even numbers, $2n+3$ on odd numbers. -/
def phiH (n : ℕ) : ℕ := if n % 2 = 0 then 2 * n else 2 * n + 3

/-- The relation of Proposition `prop:sharp-h`: $y\prec_h x \iff \Phi_h(y)<\Phi_h(x)$. -/
def precH (y x : ℕ) : Prop := phiH y < phiH x

/-- **Proposition `prop:sharp-h` (a)** (automaticity). Of the paper statement "For every $k\ge2$, the relation $\prec_h$ is
$k$-automatic, transitive and well-founded.", the part "$k$-automatic". Every base `k ≥ 2` (bases that are not powers of 2
and bases `2^e` alike). `R3.F34.l4_Rec k R` means "recognized in base `k` with least-significant-digit alignment by an automaton with finitely many states in `Type`"
(an existence claim, so the universe `Type` for the state type suffices). -/
def prop73aAuto_stmt : Prop :=
  ∀ k : ℕ, 2 ≤ k → R3.F34.l4_Rec k precH

/-- **Proposition `prop:sharp-h` (a)** (transitivity). -/
def prop73aTrans_stmt : Prop :=
  ∀ x y z : ℕ, precH x y → precH y z → precH x z

/-- **Proposition `prop:sharp-h` (a)** (well-foundedness). -/
def prop73aWF_stmt : Prop :=
  WellFounded precH

/-- **Proposition `prop:sharp-h` (b)**. Paper statement: "$h(n)\prec_h n$ for every $n\ge3$." -/
def prop73b_stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → precH (hMap n) n

/-- **Proposition `prop:sharp-h` (c)**. Paper statement: "$h^i(n)\le n+1$ for all $n\ge1$ and $i\in\mathbb N$." -/
def prop73c_stmt : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ i, hMap^[i] n ≤ n + 1

/-- **Proposition `prop:sharp-h`** in full (the conjunction of (a), (b), (c)). -/
def prop73_stmt : Prop :=
  (∀ k : ℕ, 2 ≤ k → R3.F34.l4_Rec k precH) ∧ prop73aTrans_stmt ∧ prop73aWF_stmt ∧
    prop73b_stmt ∧ prop73c_stmt

end Collatz.Buchi.R3.C
