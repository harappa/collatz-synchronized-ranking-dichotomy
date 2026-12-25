import CollatzProof.Buchi.R3.Q5ORD.Statements
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.EReal.Basic

/-!
# Statements of `R3/Q5UB` for the accompanying paper (`Q5UB.q5ub`, `Q5UB.q5usual`, the example $f$)

Source: the written proof (setting, lemma 1, lemma 2, theorem `Q5UB.q5ub`, proposition `Q5UB.q5usual`, observations).





Only the statements (`def …_stmt : Prop`) and the definitions they need are here. No proofs are written.

Notation: `R y x` is `y ≺ x`. The maps of the family use the existing `Collatz.SyncDicho.FMap` with modulus $M = 2^m$, and the predicate
`Q5ORD.AllD2` of `R3/Q5ORD` (every class is active with denominator 2) is imposed. The correspondence with the paper's family ($A_s \ge 1$ odd, $A_ss + b_s$ even, mapping positive integers
to positive integers) is as in the note at the head of `Q5ORD/Statements.lean`. The edges of the abstraction graph are `FMap.Edge` (in the family,
$t \equiv (A_ss+b_s)/2 \pmod{M/2}$), walks are `FMap.Walk`, closed walks are `FMap.ClosedWalk`, components are
`Q5ORD.SameComp`, and the number of falling seeds is `Q5ORD.Fcount` (with values in $\mathbb N_\infty$). Automatic in base 2 (least-significant-digit alignment) is
`R3.F34.l4_Rec 2`.

**Correspondence with the paper (before, after, reason)**:
* The definition of $h$. Paper: $h_C := \inf_{\beta\ge0}\log_2\rho(P_\beta\vert_C)$, $h_{\mathrm{inv}} := \max_C h_C$ (over the components containing a cycle;
  $-\infty$ if there are none), $h_{\mathrm{walk}} := \inf_{\beta\ge0}\log_2\rho(P_\beta)$. After: written as in the paper with Mathlib's
  `spectralRadius ℂ` (the spectral radius of the matrix mapped to a complex matrix, `rhoR`) (`hC`, `hInv`, `hWalk`).
  Mathlib's `spectralRadius` is the supremum over the `quasispectrum`, which for unital algebras is the spectrum $\cup\{0\}$. Adding 0 to a supremum of nonnegative values
  does not change it, so the value is the paper's $\rho$.
  $P_\beta\vert_C$ is the principal submatrix on the subtype of the vertices of $C$ (`Matrix.submatrix`). The values are in `EReal`, $[-\infty, \infty]$
  ($\log_2 0 = -\infty$ is `lg2E`). Alongside, versions written with the growth of the sums of walk weights $Z_n = \mathbf 1^\top P^n\mathbf 1$,
  $\inf_{n\ge1} n^{-1}\log_2 Z_n$ (`growth`, equal to the $\lim$ by submultiplicativity), are given (`hCG`, `hInvG`, `hWalkG`), and
  that the two are **the same number** (for nonnegative matrices, $\log_2\rho(P) = \inf_{n\ge1}n^{-1}\log_2\mathbf 1^\top P^n\mathbf 1$;
  Gelfand's formula and submultiplicativity) is the statement `spec_growth_stmt`. The proof machinery is built with the walk-sum versions, and the paper's versions are
  reached through `spec_growth_stmt` (modules `U_SPECa` and `U_SPECb`). Mathlib has no Perron–Frobenius theorem, but this equivalence does not need it.
* The shape of the conclusion of the theorem. Paper: "for every $\eta > 0$ and $B$ there is $n_0$ such that $F(n) \le 2^{(h+\eta)n}$ for $n \ge n_0$
  (if $h = -\infty$, then $\le 2^{-Kn}$ for every $K$, that is, 0)". After: "for every real $c$ with $h < c$ and every $B$ there is $n_0$ such that,
  for $n \ge n_0$, $F(n)$ is finite and $\le 2^{cn}$". If $h$ is finite this is the same as $c = h + \eta$ ($\eta > 0$); if $h = -\infty$, the same as
  $c = -K$; so the two are **equivalent**. "That is, 0" is the separate statement `q5ub_zero_stmt`.
* The numbering in $\prec_{\mathrm{lev}}$. Paper: "number the components by $\mathrm{lev}$ in a topological order of the DAG of components ($s \to t$ implies
  $\mathrm{lev}(t) \le \mathrm{lev}(s)$, with equality only in the same component)". After: the claim is made for **every**
  $\mathrm{lev} : \mathbb Z/M \to \mathbb N$ satisfying this condition (`LevAdm`; different components may have the same number).
  The existence of such a numbering is `levAdm_exists_stmt`.
* Lemma 1 (the Terras bijection) is written as the conjunction of three parts on residues $\bmod M2^n$ and walks: "the image is a walk", "the same sequence of classes $\iff$ the same residue"
  (right to left is "well defined as a map", left to right is "injective"), and "surjective" (read on positive representatives; every residue class has a positive
  representative, so this is equivalent).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal

/-! ## §1 Weighted matrices and $h$ (the written proof's setting) -/

section Defs

variable {M : ℕ} (g : FMap M)

/-- The component $C(s)$ contains a cycle (the written proof's "strongly connected component $C$ (containing a cycle)"): there is a closed walk through a vertex of the same component as $s$. -/
def CycComp (s : Fin M) : Prop :=
  ∃ (L : ℕ) (p : ℕ → Fin M), g.ClosedWalk L p ∧ SameComp g s (p 0)

/-- The type (subtype) of the vertices of the component $C(s_0)$. -/
abbrev Comp (s₀ : Fin M) : Type := {s : Fin M // SameComp g s s₀}

/-- The finite type structure on the vertices of a component (the predicate is handled classically). -/
noncomputable instance instFintypeComp (s₀ : Fin M) : Fintype (Comp g s₀) := by
  classical exact Subtype.fintype _

open Classical in
/-- The written proof's weighted matrix $P_\beta[u, v] := (A_u/2)^\beta$ (when $u \to v$), and 0 otherwise. -/
noncomputable def Pw (β : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  fun u v => if g.Edge u v then ((g.coefA u : ℝ) / 2) ^ β else 0

open Classical in
/-- The written proof's $P_\beta\vert_C$ (the principal submatrix on the vertices of $C = C(s_0)$). -/
noncomputable def PwC (β : ℝ) (s₀ : Fin M) : Matrix (Comp g s₀) (Comp g s₀) ℝ :=
  (Pw g β).submatrix Subtype.val Subtype.val

end Defs

/-- The spectral radius $\rho(P)$ of a real square matrix: map it to a complex matrix and take Mathlib's `spectralRadius ℂ` (the supremum of the absolute values of the spectrum,
with values in $[0, \infty]$; literally the supremum over the `quasispectrum`, with the same value: see the note at the head of this file). -/
noncomputable def rhoR {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (P.map (fun r : ℝ => (r : ℂ)))

/-- $\log_2$ from $[0,\infty]$ to $[-\infty,\infty]$ ($\log_2 0 = -\infty$, $\log_2\infty = \infty$). -/
noncomputable def lg2E (r : ℝ≥0∞) : EReal :=
  if r = 0 then ⊥ else if r = ⊤ then ⊤ else ((Real.logb 2 r.toReal : ℝ) : EReal)

/-- The sum of walk weights $Z_n(P) := \mathbf 1^\top P^n\mathbf 1$ (the sum of the entries of a matrix power). -/
noncomputable def Zsum {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (n : ℕ) : ℝ :=
  ∑ u, ∑ v, (P ^ n) u v

/-- $n^{-1}\log_2 z$ in `EReal` ($-\infty$ if $z \le 0$; this avoids the convention $\log 0 = 0$ of `Real.logb`). -/
noncomputable def lgRate (z : ℝ) (n : ℕ) : EReal :=
  if 0 < z then ((Real.logb 2 z / n : ℝ) : EReal) else ⊥

/-- The growth $\inf_{n \ge 1} n^{-1}\log_2 Z_n(P)$ (for nonnegative $P$ it equals the $\lim$ by submultiplicativity, and equals $\log_2\rho(P)$:
`spec_growth_stmt`). -/
noncomputable def growth {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) : EReal :=
  ⨅ (n : ℕ) (_ : 1 ≤ n), lgRate (Zsum P n) n

section H

variable {M : ℕ} (g : FMap M)

/-- The written proof's $h_C := \inf_{\beta \ge 0}\log_2\rho(P_\beta\vert_C)$ ($C = C(s_0)$). -/
noncomputable def hC (s₀ : Fin M) : EReal :=
  ⨅ (β : ℝ) (_ : 0 ≤ β), lg2E (rhoR (PwC g β s₀))

/-- The written proof's $h_{\mathrm{inv}}(g) := \max_C h_C$ (over the components $C$ containing a cycle; $-\infty$ if there are none: the empty supremum is `⊥`).
The same component is counted once for each of its representatives, which does not change the supremum. -/
noncomputable def hInv : EReal :=
  ⨆ (s₀ : Fin M) (_ : CycComp g s₀), hC g s₀

/-- The written proof's $h_{\mathrm{walk}}(g) := \inf_{\beta \ge 0}\log_2\rho(P_\beta)$ (the whole graph). -/
noncomputable def hWalk : EReal :=
  ⨅ (β : ℝ) (_ : 0 ≤ β), lg2E (rhoR (Pw g β))

/-- The walk-sum version of $h_C$: $\inf_{\beta\ge0}\inf_{n\ge1} n^{-1}\log_2\mathbf 1^\top(P_\beta\vert_C)^n\mathbf 1$. -/
noncomputable def hCG (s₀ : Fin M) : EReal :=
  ⨅ (β : ℝ) (_ : 0 ≤ β), growth (PwC g β s₀)

/-- The walk-sum version of $h_{\mathrm{inv}}$. -/
noncomputable def hInvG : EReal :=
  ⨆ (s₀ : Fin M) (_ : CycComp g s₀), hCG g s₀

/-- The walk-sum version of $h_{\mathrm{walk}}$. -/
noncomputable def hWalkG : EReal :=
  ⨅ (β : ℝ) (_ : 0 ≤ β), growth (Pw g β)

/-! ## §2 The two orders -/

/-- The condition on a numbering $\mathrm{lev}$ (the written proof's "number the components in a topological order of the DAG of components ($s \to t$ implies $\mathrm{lev}(t) \le
\mathrm{lev}(s)$, with equality only in the same component)"). Being constant on components follows from the first part. -/
def LevAdm (lev : Fin M → ℕ) : Prop :=
  (∀ s t, g.Edge s t → lev t ≤ lev s) ∧ (∀ s t, g.Edge s t → lev t = lev s → SameComp g s t)

/-- The written proof's lexicographic order by levels: $y \prec_{\mathrm{lev}} x :\iff \mathrm{lev}(y \bmod M) < \mathrm{lev}(x \bmod M)$,
or they are equal and $y < x$. `levRel g lev y x` is $y \prec_{\mathrm{lev}} x$. -/
def levRel (lev : Fin M → ℕ) (y x : ℕ) : Prop :=
  lev (g.cls y) < lev (g.cls x) ∨ (lev (g.cls y) = lev (g.cls x) ∧ y < x)

/-! ## §3 The quantities of lemma 2 -/

/-- The written proof's $r_t := \prod_{j<t}(A_{s_j}/2)$ ($s_j = g^j(x) \bmod M$). -/
noncomputable def rW (x t : ℕ) : ℚ :=
  ∏ j ∈ Finset.range t, ((g.coefA (g.cls (g.step^[j] x)) : ℚ) / 2)

/-- The written proof's $\beta_t := \sum_{j<t} b_{s_j}2^j/\prod_{i\le j}A_{s_i}$. -/
noncomputable def betaW (x t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range t, (g.coefB (g.cls (g.step^[j] x)) : ℚ) * 2 ^ j /
    ∏ i ∈ Finset.range (j + 1), (g.coefA (g.cls (g.step^[i] x)) : ℚ)

/-- The written proof's $b_{\max} := \max_s\lvert b_s\rvert$. -/
def bmax : ℕ := Finset.univ.sup (fun s : Fin M => (g.coefB s).natAbs)

end H

/-! ## §4 Lemma 1, lemma 2 -/

/-- **Lemma 1 (the Terras bijection, family version)** (lemma 1 of the written proof). The written proof's statement:
"For $n \ge 0$, $z \bmod M2^n \mapsto (s_0, \dots, s_n)$, $s_t := g^t(z) \bmod M$, is a bijection from the residues $\bmod M2^n$ to
the walks of length $n$ of $\Gamma(g)$."

All hypotheses: $M = 2^m$ (in the type; $m \ge 1$ from `two_le`), `AllD2` (every class active, denominator 2), (F1) to (F4).
The four conjuncts: (i) the sequence of classes of the orbit of a positive $z$ is a walk; (ii)(iii) the sequences are equal $\iff$ $z \equiv z' \pmod{M2^n}$ (well-definedness and injectivity);
(iv) every walk is the sequence of some positive $z$ (surjectivity). -/
def lemma1_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → ∀ n : ℕ,
    (∀ z, 1 ≤ z → g.Walk n (fun t => g.cls (g.step^[t] z))) ∧
    (∀ z z', 1 ≤ z → 1 ≤ z' →
      ((∀ t ≤ n, g.cls (g.step^[t] z) = g.cls (g.step^[t] z')) ↔
        z % (2 ^ m * 2 ^ n) = z' % (2 ^ m * 2 ^ n))) ∧
    (∀ p : ℕ → Fin (2 ^ m), g.Walk n p → ∃ z, 1 ≤ z ∧ ∀ t ≤ n, g.cls (g.step^[t] z) = p t)

/-- **Lemma 2 (the affine form)** (lemma 2 of the written proof). The written proof's statement: "For $x$ in the class of a walk $(s_0, \dots, s_t)$,
$g^t(x) = r_t(x + \beta_t)$, $r_t := \prod_{j<t}(A_{s_j}/2)$, $\beta_t := \sum_{j<t} b_{s_j}2^j/\prod_{i\le j}A_{s_i}$.
Hence $\lvert\beta_t\rvert \le (b_{\max}/2)\sum_{j=1}^{t}1/r_j$."

All hypotheses: $M = 2^m$, `AllD2`, $x \ge 1$. $r_t$, $\beta_t$ are defined by the walk of $x$ itself (the values are the same for the $x$ with the same walk, so this is
equivalent to the written proof's "for $x$ in the class of the walk"). The equality is in $\mathbb Q$. -/
def lemma2_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → ∀ x : ℕ, 1 ≤ x → ∀ t : ℕ,
    ((g.step^[t] x : ℕ) : ℚ) = rW g x t * ((x : ℚ) + betaW g x t) ∧
    |betaW g x t| ≤ ((bmax g : ℚ) / 2) * ∑ j ∈ Finset.Icc 1 t, 1 / rW g x j

/-! ## §5 Properties of the order $\prec_{\mathrm{lev}}$ -/

/-- **Properties of $\prec_{\mathrm{lev}}$** (the preamble of theorem `Q5UB.q5ub` in the written proof). The written proof's statement: "$\prec_{\mathrm{lev}}$ is 2-automatic
(least-significant-digit alignment), transitive and well-founded."

Hypotheses: only $M = 2^m$ and the numbering $\mathrm{lev}$ (neither `LevAdm` nor `AllD2` is needed; a strengthening). Conclusion: automatic in base 2
(`l4_Rec 2`, least-significant-digit alignment; bases that are not powers of 2 and the bases $2^e$ ($e \ge 2$) are not claimed), irreflexive, transitive, trichotomous and well-founded
(a well-order). -/
def lev_order_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)) (lev : Fin (2 ^ m) → ℕ),
    R3.F34.l4_Rec 2 (levRel g lev) ∧ (∀ x, ¬ levRel g lev x x) ∧
    (∀ x y z, levRel g lev x y → levRel g lev y z → levRel g lev x z) ∧
    (∀ x y, levRel g lev x y ∨ x = y ∨ levRel g lev y x) ∧ WellFounded (levRel g lev)

/-- The written proof's "number the components in a topological order of the DAG of components" is possible (implicitly assumed in the written proof). It follows from `exists_level` of `R3/Q5ORD`. -/
def levAdm_exists_stmt : Prop :=
  ∀ (M : ℕ) (g : FMap M), ∃ lev : Fin M → ℕ, LevAdm g lev

/-! ## §6 Theorem `Q5UB.q5ub`, proposition `Q5UB.q5usual` -/

/-- **Theorem `Q5UB.q5ub`** (theorem `Q5UB.q5ub` of the written proof). The written proof's statement:
"For every $\eta > 0$ and $B$ there is $n_0$ such that $F_{\prec_{\mathrm{lev}}}(n) \le 2^{(h_{\mathrm{inv}}(g) + \eta)n}$ for $n \ge n_0$
(if $h_{\mathrm{inv}} = -\infty$, then $\le 2^{-Kn}$ for $n \ge n_0$ for every $K$, that is, 0)."

All hypotheses: $M = 2^m$, `AllD2` (every class active, denominator 2), (F1) to (F4), the condition `LevAdm` on the numbering.
Base 2 ($n$ is the number of bits, `bitLen`), $\prec_{\mathrm{lev}}$ with least-significant-digit alignment (2-automatic, transitive and well-founded by `lev_order_stmt`),
the test at every step (all $1 \le t \le n$), cutoff $B$. $h_{\mathrm{inv}}$ is the written proof's definition by spectral radii (`hInv`).
The conclusion is in the form "for every real $c$ with $h_{\mathrm{inv}} < c$", equivalent to the written proof's form with $\eta$, $K$ (see the note at the head of this file). That $F$ is finite is
also included (the value of `Fcount` is a natural number). The order of the quantifiers is the written proof's, $\forall B\,\exists n_0$ (it has been observed that $n_0$ does not depend on $B$,
but the statement follows the written proof). -/
def q5ub_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → ∀ lev : Fin (2 ^ m) → ℕ, LevAdm g lev →
    ∀ c : ℝ, hInv g < (c : EReal) → ∀ B : ℕ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ N : ℕ, Fcount g (levRel g lev) B n = N ∧ (N : ℝ) ≤ (2 : ℝ) ^ (c * n)

/-- **"That is, 0" of theorem `Q5UB.q5ub`**. The written proof's statement: "if $h_{\mathrm{inv}} = -\infty$, then for every $K$ and $n \ge n_0$,
$\le 2^{-Kn}$, that is, 0." It follows from `q5ub_stmt` with $c = -1$. -/
def q5ub_zero_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → ∀ lev : Fin (2 ^ m) → ℕ, LevAdm g lev →
    hInv g = ⊥ → ∀ B : ℕ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Fcount g (levRel g lev) B n = 0

/-- **Proposition `Q5UB.q5usual`** (proposition `Q5UB.q5usual` of the written proof). The written proof's statement: "By the same proof (without restriction to components),
$F_<(n) \le 2^{(h_{\mathrm{walk}}(g) + \eta)n}$." The quantification is that of `Q5UB.q5ub` (for every $\eta > 0$ and $B$ there is $n_0$).

All hypotheses: $M = 2^m$, `AllD2`, (F1) to (F4). The order is the usual $<$ (`fun y x => y < x`). $h_{\mathrm{walk}}$ is the written proof's definition by
spectral radii (`hWalk`). The shape of the conclusion is that of `q5ub_stmt` (the equivalent form with $c$).
The written proof says nothing when $h_{\mathrm{walk}} = -\infty$, but the statement gives a bound for every real $c$ from `⊥ < (c : EReal)` (0 for large $n$ if $c < 0$),
the same reading as the literal $2^{-\infty} = 0$. -/
def q5usual_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g →
    ∀ c : ℝ, hWalk g < (c : EReal) → ∀ B : ℕ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ N : ℕ, Fcount g (fun y x => y < x) B n = N ∧ (N : ℝ) ≤ (2 : ℝ) ^ (c * n)

/-! ## §7 The two definitions of $h$ give the same number; the main theorems in the walk-sum versions -/

/-- **The spectral radius and the growth of walk sums** (not a claim of the written proof; a statement that the rewritten definition gives the same number): for nonnegative real
square matrices, $\log_2\rho(P) = \inf_{n \ge 1} n^{-1}\log_2\mathbf 1^\top P^n\mathbf 1$ (both may be $-\infty$).
The index type is an arbitrary finite type (used for the subtypes of components). -/
def spec_growth_stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ), (∀ u v, 0 ≤ P u v) →
    lg2E (rhoR P) = growth P

/-- The walk-sum version of theorem `Q5UB.q5ub` (`hInvG`). Equivalent to `q5ub_stmt` under `spec_growth_stmt`. The proof machinery is built in this form. -/
def q5ub_G_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → ∀ lev : Fin (2 ^ m) → ℕ, LevAdm g lev →
    ∀ c : ℝ, hInvG g < (c : EReal) → ∀ B : ℕ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ N : ℕ, Fcount g (levRel g lev) B n = N ∧ (N : ℝ) ≤ (2 : ℝ) ^ (c * n)

/-- The walk-sum version of proposition `Q5UB.q5usual` (`hWalkG`). -/
def q5usual_G_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g →
    ∀ c : ℝ, hWalkG g < (c : EReal) → ∀ B : ℕ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ N : ℕ, Fcount g (fun y x => y < x) B n = N ∧ (N : ℝ) ≤ (2 : ℝ) ^ (c * n)

/-! ## §8 The example $f$ (the map of the accompanying paper, $M = 8$) -/

/-- **$h_{\mathrm{inv}}$ of the example $f$** (the example of the observations of the written proof). The written proof's statement: "For the component $\{7\}$ (an expanding
self-loop, entropy 0), $h = 0$; the component $\{1,5\}$ is only contracting, with $-\infty$. $h_{\mathrm{inv}} = 0$." (The component $\{0\}$ also has $-\infty$.)
The map is the `FMap 8` with the branches `fBr` of `R3/Q5ORD` (its existence is `exF_stmt` of `R3/Q5ORD`). -/
def exF_hinv_stmt : Prop :=
  ∀ g : FMap (2 ^ 3), (∀ s, g.br s = some (fBr s)) → hInv g = 0

/-- **$h_{\mathrm{walk}} > 0$ for the example $f$** (written proof). The written proof's statement: "The value of the whole formula is
$h_{\mathrm{walk}}(f) = 0.36907 > 0$." The value $0.36907$ is a value from a numerical table in the written proof, and the closed form $1 - 1/\log_2 3$ is shown
in the written proof ($\rho(P_\beta) = \max(2^{1-\beta}, (3/2)^\beta, 2^{-\beta})$, from the components $\{1,5\}$, $\{7\}$, $\{0\}$, the others 0; the $\inf_\beta$ is
attained at $\beta^\ast = 1/\log_2 3$). The statement says only that it is positive (a weakening; the statement of the value
`hWalk g = ((1 - 1 / Real.logb 2 3 : ℝ) : EReal)` is not added; the theorems on the value go only as far as the lower bound
of `exF_hwalk_third_stmt`). -/
def exF_hwalk_stmt : Prop :=
  ∀ g : FMap (2 ^ 3), (∀ s, g.br s = some (fBr s)) → (0 : EReal) < hWalk g

/-- $h_{\mathrm{walk}} \ge 1/3$ for the example $f$ (optional; the route of the proof of `exF_hwalk_stmt`: $\max(1-\beta, \beta\log_2\tfrac32) \ge \tfrac13$).
A lower bound for the written proof's value $0.36907$, weaker than the written proof's claim. -/
def exF_hwalk_third_stmt : Prop :=
  ∀ g : FMap (2 ^ 3), (∀ s, g.br s = some (fBr s)) → (((1 : ℝ) / 3 : ℝ) : EReal) ≤ hWalk g

/-- **The two quantities differ for the example $f$** (paper; "the example $f$ for which the whole formula is not optimal"):
$h_{\mathrm{inv}}(f) = 0 < h_{\mathrm{walk}}(f)$. -/
def exF_gap_stmt : Prop :=
  ∀ g : FMap (2 ^ 3), (∀ s, g.br s = some (fBr s)) → hInv g = 0 ∧ hInv g < hWalk g

/-- **For the example $f$ the whole formula is not optimal** (written proof; "the example $f$ for which the whole formula is not optimal"). The written proof's statement:
"The value of the whole formula is $h_{\mathrm{walk}}(f) = 0.36907 > 0$. However, $f$ has a 2-automatic well-founded order that descends at every step, and
there are no falling seeds." The existence of the order comes from `q5ord_F_stmt` of `R3/Q5ORD`. **This statement is weaker than the written proof**: the written proof's "descends at every step"
(`∀ x, B < x → R (g.step x) x`) and that the relation is an order (irreflexive, trichotomous) are not included in the conclusion.
The form equivalent to the written proof is `exF_notopt_full_stmt` of `Q5UB/NotOptFull.lean`, and
this statement is its corollary (`exF_notopt_of_full`).
-/
def exF_notopt_stmt : Prop :=
  ∀ g : FMap (2 ^ 3), (∀ s, g.br s = some (fBr s)) → (0 : EReal) < hWalk g ∧
    ∃ R : ℕ → ℕ → Prop, R3.F34.l4_Rec 2 R ∧ (∀ x y z, R x y → R y z → R x z) ∧ WellFounded R ∧
      ∃ B : ℕ, ∀ B' n : ℕ, B ≤ B' → Fcount g R B' n = 0

/-- For the example $f$, $\prec_{\mathrm{lev}}$ has no falling seeds (optional; the written proof has the numerical check "0 in the exhaustive check ($n \le 24$)".
Here it is strengthened to 0 for all $n \ge 2$. For $n = 1$, $z = 1$ falls with $B = 0$). -/
def exF_lev_zero_stmt : Prop :=
  ∀ g : FMap (2 ^ 3), (∀ s, g.br s = some (fBr s)) → ∀ lev : Fin (2 ^ 3) → ℕ, LevAdm g lev →
    ∀ B n : ℕ, 2 ≤ n → Fcount g (levRel g lev) B n = 0

/-! ## §9 Observations (optional)

Observation (O3) ($h_{\mathrm{inv}} = -\infty \iff$ every closed walk is contracting; each $h_C$ is $\bot$ or $\ge 0$; there is no neutral cycle) is used by the overview of the trichotomy in the paper,
but it is outside this group, so it is not among the statements (this is not an omission; making it a statement is optional). -/

/-- **Observation $h_{\mathrm{walk}} \ge h_{\mathrm{inv}}$** (the second item of the observations of the written proof; "it follows from $\rho(P_\beta) \ge
\rho(P_\beta\vert_C)$"). Optional (an observation outside this group). -/
def hinv_le_hwalk_stmt : Prop :=
  ∀ (m : ℕ) (g : FMap (2 ^ m)), AllD2 g → hInv g ≤ hWalk g

end Collatz.Buchi.R3.Q5UB
