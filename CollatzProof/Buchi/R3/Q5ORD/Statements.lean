import CollatzProof.Buchi.R3.H2.Statements

/-!
# Statements of `R3/Q5ORD` (componentwise orders)

The source in the written proof is the theorem on componentwise orders with its proof and corollary, and the definitions of the family and of $F_\prec$.


Only the statements (`def …_stmt : Prop`) and the definitions they need are here. No proofs.

Notation: `R y x` means `y ≺ x`. The maps of the family are the existing `Collatz.SyncDicho.FMap` (the family $\mathcal F(M)$ of the
accompanying paper, branches `x ↦ (A x + b)/d`, (F1)–(F4)) with modulus $M = 2^m$, together with the predicate `AllD2` (every class is
active and $d_s = 2$). The edges of the abstraction graph are the existing `FMap.Edge`, closed walks are `FMap.ClosedWalk`, products
of multipliers are `FMap.prodA`, `FMap.prodD`. "Automatic in base 2 (least-significant-digit alignment)" is `R3.F34.l4_Rec 2` (pair
words `Collatz.Buchi.encPair`, minimal padding with 0). Width $n$ is `R3.H2.bitLen x = n` ($2^{n-1} \le x < 2^n$, `bitLen 0 = 0`).

**Correspondence with the paper (equivalent reformulations)**:
* The family $\mathcal F_2(M)$ ($M = 2^m$, $m \ge 1$, for each class $A_s \ge 1$ odd, $A_s s + b_s$ even, $A_s s' + b_s \ge 2$ at the least positive
  element $s'$ of the class, $g(x) = (A_s x + b_s)/2$) = `FMap (2 ^ m)` and `AllD2`. The condition $\gcd(A, 2^m) = 1$ of (F1) is equivalent to
  "$A$ is odd" under $2 \le 2^m$ (`two_le`, hence $m \ge 1$). (F3) is "$A_s s + b_s$ is even". (F4) is $A x + b \ge 2$ at every
  positive element of the class, which, as $A \ge 1$, is equivalent to the condition at the least positive element $s'$.
* "$\Gamma(g)$ has no component of type INF" = `¬ HasINF g`. A component of type INF: a strongly connected component having both a
  vertex of out-degree 2 within the component (a vertex with two distinct targets in the component) and an expanding cycle (a closed walk with
  $\prod A > 2^L = \prod d$). Components are defined by reachability in both directions under `Relation.ReflTransGen g.Edge`.
* The reformulation "$\iff h_{\mathrm{inv}}(g) \le 0$" of the hypothesis in the written proof is not put into the statement. The hypothesis is, as in the paper's statement,
  "no component of type INF". The side of $h$ (the spectral radius) needs further machinery and is outside these statements.
* The conclusion of the theorem, "a strict total order $\prec$ that is 2-automatic (least-significant-digit alignment), transitive and well-founded,
  and $B$, with $g(x) \prec x$ for every $x > B$": written as a conjunction of irreflexive, transitive, trichotomous (total), well-founded, `l4_Rec 2`, and
  descent at every step. The order is a relation on all of $\mathbb N$ (including $0$; as $x > B \ge 0$, the descent claim concerns positive integers only).

-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5ORD

open Collatz.SyncDicho Collatz.Buchi

/-! ## §1 The family and the abstraction graph -/

section Graph

variable {M : ℕ} (g : FMap M)

/-- The remaining conditions of the family $\mathcal F_2(M)$: every class is active and every denominator is 2. The modulus $M = 2^m$ is imposed by the type
`FMap (2 ^ m)`. -/
def AllD2 : Prop := ∀ s : Fin M, ∃ β : Branch, g.br s = some β ∧ β.d = 2

/-- Reachability in the abstraction graph (including length 0). -/
def Reach (s t : Fin M) : Prop := Relation.ReflTransGen g.Edge s t

/-- The same strongly connected component. -/
def SameComp (s t : Fin M) : Prop := Reach g s t ∧ Reach g t s

/-- An expanding closed walk: $\prod_{i<L} A_{p_i} > \prod_{i<L} d_{p_i}$ (in the family the right-hand side is $2^L$). -/
def ExpandingWalk (L : ℕ) (p : ℕ → Fin M) : Prop :=
  g.ClosedWalk L p ∧ g.prodD L p < g.prodA L p

/-- **$\Gamma(g)$ has a component of type INF**: the component of some expanding closed walk $p$ (the component of $p_0$) contains
a vertex $u$ with two distinct targets $t_1 \ne t_2$ in the component. All vertices of a closed walk lie in the same component as $p_0$,
so "the component has an expanding cycle" can be written with "the component of $p_0$". -/
def HasINF : Prop :=
  ∃ (L : ℕ) (p : ℕ → Fin M), ExpandingWalk g L p ∧
    ∃ u t₁ t₂ : Fin M, SameComp g u (p 0) ∧ SameComp g t₁ (p 0) ∧ SameComp g t₂ (p 0) ∧
      t₁ ≠ t₂ ∧ g.Edge u t₁ ∧ g.Edge u t₂

end Graph

/-! ## §2 The number of failing seeds -/

/-- $F_\prec(n)$ of the written proof (with $x > B$ imposed): the number of $x > B$ of width $n$ such that for every $1 \le t \le n$, $g^t(x) > B$
and $g^t(x) \not\prec x$. It is the cardinality `Set.encard` of a set (values in $\mathbb N_\infty$; for an infinite set it is $\top$, so `= 0` is
equivalent to "the set is empty" and is not vacuously true in the infinite case; numbers of width $n$ are less than $2^n$, so it is in fact finite). -/
noncomputable def Fcount {M : ℕ} (g : FMap M) (R : ℕ → ℕ → Prop) (B n : ℕ) : ℕ∞ :=
  {x : ℕ | B < x ∧ R3.H2.bitLen x = n ∧
    ∀ t, 1 ≤ t → t ≤ n → B < g.step^[t] x ∧ ¬ R (g.step^[t] x) x}.encard

/-! ## §3 The theorem on componentwise orders -/

/-- **The theorem on componentwise orders**. The written proof's statement:
"Let $g \in \mathcal F_2(M)$ and suppose that $\Gamma(g)$ has no component of type INF ($\iff h_{\mathrm{inv}}(g) \le 0$). Then there are a strict total
order $\prec$ that is 2-automatic (least-significant-digit alignment), transitive and well-founded, and $B$, with $g(x) \prec x$ for every $x > B$."

All the hypotheses: $M = 2^m$ (the type; $m \ge 1$ from `two_le`), `AllD2` (every class active, denominator 2), (F1)–(F4) (the structure), no component
of type INF. Conclusion: automatic only in **base 2, least-significant-digit alignment** (the written proof also has base 2 only; bases that are not powers
of 2 and bases $2^e$ ($e \ge 2$) are not claimed). The order is irreflexive, transitive, trichotomous and well-founded (a well-founded strict total
order). The descent is at **every step** (no waiting), the exceptions are $x \le B$. Without the automaticity `l4_Rec 2`, the conclusion degenerates to
an equivalent of "every orbit enters $[0, B]$". The content of the conclusion is automaticity and the termination of orbits. (F4) is expected not to be
used for the descent claim (taking $x > B$ large gives $g(x) \ge 1$); it is kept to match the definition of the family in the written proof (an expectation). -/
def q5ord_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → ¬ HasINF g →
    ∃ R : ℕ → ℕ → Prop, R3.F34.l4_Rec 2 R ∧
      (∀ x, ¬ R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧ (∀ x y, R x y ∨ x = y ∨ R y x) ∧
      WellFounded R ∧
      ∃ B : ℕ, ∀ x, B < x → R (g.step x) x

/-- **The "moreover" of the theorem on componentwise orders**. The written proof's statement: "Moreover, $F_\prec(n) = 0$ for every $n$."
$F_\prec$ is `Fcount` (with $x > B$ imposed). It is stated as a conjunction with the conclusion of `q5ord_stmt`, for the same $\prec$ and $B$.
Difference from the written proof (in the strengthening direction): $F = 0$ for every cutoff $B' \ge B$ ($B' = B$ is the written proof's form).
It follows from `q5ord_stmt` with $t = 1$ alone. It is equivalent to the main statement and adds no content. -/
def q5ord_F_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → ¬ HasINF g →
    ∃ R : ℕ → ℕ → Prop, R3.F34.l4_Rec 2 R ∧
      (∀ x, ¬ R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧ (∀ x y, R x y ∨ x = y ∨ R y x) ∧
      WellFounded R ∧
      ∃ B : ℕ, (∀ x, B < x → R (g.step x) x) ∧ ∀ B' n : ℕ, B ≤ B' → Fcount g R B' n = 0

/-- **Corollary**. The written proof's statement: "Every orbit of $g$ on the positive integers enters $[1, B]$ (otherwise it would be an infinite descending chain)."
$B$ is the $B$ of the theorem; only its existence is stated here (that it can be taken to be the same $B$ as in the theorem is `q5ord_orbit_B_stmt`). -/
def q5ord_orbit_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → ¬ HasINF g →
    ∃ B : ℕ, ∀ x, 1 ≤ x → ∃ j, 1 ≤ g.step^[j] x ∧ g.step^[j] x ≤ B

/-- The corollary in the form tied to the $B$ of the theorem (a general fact: if $\prec$ is well-founded and $g(x) \prec x$ for $x > B$, every orbit enters
$[0, B]$). Written in a form independent of the family of maps. -/
def q5ord_orbit_B_stmt : Prop :=
  ∀ (f : ℕ → ℕ) (R : ℕ → ℕ → Prop) (B : ℕ), WellFounded R → (∀ x, B < x → R (f x) x) →
    ∀ x, ∃ j, f^[j] x ≤ B

/-! ## §4 Example: the map $f$ of the accompanying paper (optional; a check that the existence part of the result on $f$ is included) -/

/-- The map $f$ of the accompanying paper as a map of $\mathcal F_2(8)$: the even classes are $(1, 0, 2)$, $3, 7$ are $(3, 1, 2)$, $1$ is
$(1, 1, 2)$, $5$ is $(1, -3, 2)$. (F1)–(F4) are checked within the construction (the proof is in the implementation). -/
def fBr (s : Fin (2 ^ 3)) : Branch :=
  if (s : ℕ) % 2 = 0 then ⟨1, 0, 2⟩
  else if (s : ℕ) % 4 = 3 then ⟨3, 1, 2⟩
  else if (s : ℕ) = 1 then ⟨1, 1, 2⟩
  else ⟨1, -3, 2⟩

/-- The example $f$: existence of a value of the structure `FMap 8`, `AllD2`, no component of type INF, and agreement with `R3.H2.fMap`
on the positive integers. In the written proof, the only expanding component of $f$ is $\{7\}$, of type EXP1. This checks that the statements
include the existence part of the result on $f$ in the accompanying paper (not the particular $\prec_f$ or the form with $n \ge 3$). -/
def exF_stmt : Prop :=
  ∃ g : FMap (2 ^ 3), (∀ s, g.br s = some (fBr s)) ∧ AllD2 g ∧ ¬ HasINF g ∧
    ∀ n, 1 ≤ n → g.step n = R3.H2.fMap n

end Collatz.Buchi.R3.Q5ORD
