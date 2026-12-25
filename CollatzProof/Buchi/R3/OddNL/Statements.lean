/-
Statements for formalizing `OddNL.oddNL` together with `OddNL.coverL` (without hypotheses).

The statements follow the written proof (the covering lemma `OddNL.coverL`, theorem `OddNL.oddNL`, and the primed window lemma of stage 5 of the proof of `OddNL.oddNL`).



**Targets of the main theorems (the existing statements of `R3/H5` are used as they are; they are not redefined here)**:
* `oddNL : H5.oddNL_stmt.{u}` (theorem `OddNL.oddNL`, `R3/H5/Statements.lean`)
* `coverL : H5.HypCoverL` (the corollary of lemma `OddNL.coverL`: "$M_{\mathrm{cov}}(U,\kappa) = O_U(\kappa\log\kappa)$ for $\kappa \ge 2$")

What this file adds is **the written proof's statement itself** of `OddNL.coverL` (`coverL_stmt`; stronger than the corollary `HypCoverL`:
a lower bound for the number of representations, and the condition in the form $U[(1+U\rho^m)^{n_0-1}-1] \le \frac12$), its sufficient condition "for example"
(`coverL_suff_stmt`), the remark (false if $n_0 = 1$ is allowed, `coverL_n0one_false_stmt`), and the real form of the primed window lemma of stage 5 of `OddNL.oddNL`
(`winPrime_stmt`). The latter two and W′ are **optional** (the proof route of `OddNL.oddNL` uses the natural-number form `H5.winCountPert`).

The conventions on orientation and encoding are as at the beginning of `R3/H5/Statements.lean` (the written proof's $y \prec x$ is Lean's `R y x`).

This file has no `sorry` and no additional axioms. It contains only definitions and statements (`*_stmt`).
-/
import CollatzProof.Buchi.R3.H5.Statements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

namespace Collatz.Buchi.R3.OddNL

open Collatz.Buchi

/-! ## Definitions -/

/-- $f(r)$ of the written proof (stage 1 of the proofs): the number of subset sums of $\{U^i : 0 \le i < M\}$ that are $r$ modulo $2^\kappa$
(the number of index sets $S \subseteq \{0, \dots, M-1\}$). -/
def repCount (U κ M r : ℕ) : ℕ :=
  ((Finset.range M).powerset.filter (fun S => (∑ i ∈ S, U ^ i) % 2 ^ κ = r)).card

/-- $\rho := \cos(\pi/U^2)$ of the written proof. It is different from $\rho_U = \cos(\pi/(2U))$ of the covering lemma of the written proof (the written proof uses two different $\rho$).
-/
noncomputable def rhoU (U : ℕ) : ℝ := Real.cos (Real.pi / (U : ℝ) ^ 2)

/-- The left-hand side of the written proof's condition $U\bigl[(1 + U\rho^m)^{n_0-1} - 1\bigr] \le \frac12$. -/
noncomputable def coverLHS (U n0 m : ℕ) : ℝ :=
  (U : ℝ) * ((1 + (U : ℝ) * rhoU U ^ m) ^ (n0 - 1) - 1)

/-- $n_0$ of the written proof: the least integer with $n_0 \ge 2$ and $U^{n_0} > 2^\kappa$. -/
def IsN0 (U κ n0 : ℕ) : Prop :=
  2 ≤ n0 ∧ 2 ^ κ < U ^ n0 ∧ ∀ n, 2 ≤ n → 2 ^ κ < U ^ n → n0 ≤ n

/-! ## Statement: lemma `OddNL.coverL` -/

/-- **Lemma `OddNL.coverL`**. Let $U \ge 3$ be odd, $\kappa \ge 1$, $q := 2^\kappa$, $n_0$ the least integer with
$n_0 \ge 2$ and $U^{n_0} > 2^\kappa$, and $\rho := \cos(\pi/U^2)$. If an integer $m \ge 1$ satisfies
$U[(1 + U\rho^m)^{n_0-1} - 1] \le \frac12$, then for every $M \ge mn_0$, every residue modulo $2^\kappa$ is
a subset sum of $\{U^i\}_{i<M}$, with at least $2^{M-\kappa}/2$ representations.

- "At least $2^{M-\kappa}/2$ representations" is written over the reals as $2^M/2^\kappa/2 \le f(r)$ (equivalent; meaningful even for $M < \kappa$).
- "Every residue" means $0 \le r < 2^\kappa$. Since the count is positive, the covering follows (`H5.CoversBy`).
- The written proof's proof (stages 1–4) does not use the minimality of $n_0$ (only $n_0 \ge 2$ and $U^{n_0} > 2^\kappa$). The statement keeps the minimality, as in the written proof. -/
def coverL_stmt : Prop :=
  ∀ U κ n0 m : ℕ, Odd U → 3 ≤ U → 1 ≤ κ → IsN0 U κ n0 → 1 ≤ m →
    coverLHS U n0 m ≤ 1 / 2 →
    ∀ M, m * n0 ≤ M → ∀ r, r < 2 ^ κ → (2 : ℝ) ^ M / 2 ^ κ / 2 ≤ (repCount U κ M r : ℝ)

/-- **The sufficient condition "for example" of `OddNL.coverL`** (the end of stage 4 of the proof): if $m \ge \log(4U^2(n_0-1))/\log(1/\rho)$,
then the condition $U[(1+U\rho^m)^{n_0-1} - 1] \le \frac12$ holds. Since $n_0 \ge 2$, the right-hand side is positive, and $m \ge 1$ follows.
(The minimality of $n_0$ is not needed here; the written proof does not use it at this step either.) -/
def coverL_suff_stmt : Prop :=
  ∀ U n0 m : ℕ, Odd U → 3 ≤ U → 2 ≤ n0 →
    Real.log (4 * (U : ℝ) ^ 2 * ((n0 - 1 : ℕ) : ℝ)) / Real.log (1 / rhoU U) ≤ (m : ℝ) →
    coverLHS U n0 m ≤ 1 / 2

/-- **The remark on `OddNL.coverL`**: the form allowing $n_0 = 1$ ($U > 2^\kappa$) is false. For $n_0 = 1$
the left-hand side of the condition is $U[(1+U\rho^m)^0 - 1] = 0$, so the condition holds unconditionally. The form allowing it (with the count of representations)
implies "if $U > 2^\kappa$ and $M \ge 1$, then covering", so the stronger "negation of the covering form" is stated here. The written proof's counterexample is $U = 5$, $\kappa = 2$, $M = 1$ (subset sums $\{0, 1\}$). **Optional**. -/
def coverL_n0one_false_stmt : Prop :=
  ¬ ∀ U κ M : ℕ, Odd U → 3 ≤ U → 1 ≤ κ → 2 ^ κ < U → 1 ≤ M → H5.CoversBy U κ M

/-! ## Statement: the primed window lemma (stage 5 of the proof of `OddNL.oddNL`). **Optional** -/

/-- **The primed window lemma** (stage 5 of the proof of `OddNL.oddNL`; Archimedean). Let $N' > 0$ and $c$ be reals,
$e : [0, k^L) \to [0, N')$ any function, and $h' \ge 0$, $w \ge 1$ integers, with $N' \le k^{h'}$ and $4k^{h'+w-L} \le N'$.
Then for each $\omega$, $\#\{0 \le s < k^L : \lfloor(c + e(s) + N's)/k^{h'}\rfloor \equiv \omega \pmod{k^w}\} \le 6k^{L-w}$.

- The written proof states it in the context of odd bases $k \ge 3$. The proof (the window lemma applied twice) does not depend on the base, so it is written
  for $k \ge 2$ (**stronger than the written proof**; the form for odd bases follows from it).
- $4k^{h'+w-L} \le N'$ is written as $4k^{h'+w} \le N'k^L$ (equivalent). $\omega$ is an integer, and the congruence is `Int.emod`.
- $w \le L$ is not assumed (if $w > L$, the hypothesis $4k^{h'+w} \le N'k^L \le k^{h'+L}$ fails, so the statement is vacuous).
- The proof route of `OddNL.oddNL` uses the natural-number form `H5.winCountPert` (slopes made integral with denominator $D$), so this real form is optional.
- **Statement only; there is no proof.** -/
def winPrime_stmt : Prop :=
  ∀ (k L h w : ℕ) (N' c : ℝ) (e : ℕ → ℝ), 2 ≤ k → 0 < N' → 1 ≤ w →
    (∀ s, s < k ^ L → 0 ≤ e s ∧ e s < N') →
    N' ≤ (k : ℝ) ^ h → 4 * (k : ℝ) ^ (h + w) ≤ N' * (k : ℝ) ^ L →
    ∀ ω : ℤ, ((Finset.range (k ^ L)).filter (fun s =>
        ⌊(c + e s + N' * s) / (k : ℝ) ^ h⌋ % (k : ℤ) ^ w = ω % (k : ℤ) ^ w)).card
      ≤ 6 * k ^ (L - w)

end Collatz.Buchi.R3.OddNL
