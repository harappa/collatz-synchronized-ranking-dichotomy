import CollatzProof.Buchi.LemmaB
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Statements of `R3/Z50` (`Z50.claimA_stmt` and `Z50.claimB_stmt`: the barrier for functions of the window counts)

Source: the written proof of `Z50.claimA_stmt` and `Z50.claimB_stmt`, and the notation it uses.
No proofs are written here (only the statements and the definitions they need).

Notation: base 2. $\mathrm{bin}(n)$ is the binary word of $n$ (from the top digit, without leading 0, of length $\ell(n)$).
For $n$ with $\ell(n) \ge b$, $c_b(n) \in \mathbb N^{\{0,1\}^b}$ is the tuple of counts of the windows of length $b$ (inside the word only, not cyclically), and
$\mu_b(n) = c_b(n)/(\ell(n) - b + 1)$ is the empirical distribution. $T$ is `Collatz.Buchi.T` (`LemmaB.lean`: $n/2$ (even),
$(3n+1)/2$ (odd), `T 0 = 0`).

Corrections to the written proof (and where they apply):
* In the steps $b = 3, 4, 5$ of `Z50.claimA_stmt`, "for some $k_0$ ..." should read "for some $k_0 \ge i + b - 1$ ...".
  It does not affect the statements (only the steps of the proof). On the route of the implementation, $k = i + b - 1 + j$ ($j \ge 0$), and the hypothesis of pumping is put into the type.
* In the hand check for $b = 4$ of `Z50.claimA_stmt`, "$k-2$ copies of $1111$" is $k - 3$ copies on both sides ($k \ge 5$).
  It does not affect the statements.
* `Z50.claimB_stmt` is only in the **intensional** form ($V = \Psi\circ\mu_b$), base 2, with $\Psi$ continuous, as a function on $\Delta$, at each point of $M_b$
  (`claimB_stmt` below). The bounded wait for the extensional form (E) $V = \ell\cdot\Psi\circ\mu_b$ is left open in the written proof, so it is
  outside this statement. In the first step, the case $\nu = \delta_{00}$ is "obtain $\Psi(\delta_{00}) \ge \Psi(N(0,y,z))$ by continuity at $\delta_{00}$".
  The route of the implementation does not use this case.

The types of the common hypotheses (every time): automaticity is not assumed. Well-foundedness, being bounded below and a uniform $\delta$ are not assumed. The base is 2 only
(neither bases that are not powers of 2 nor bases $2^e$ ($e \ge 2$) are treated; $b$ is the **width** of a window, not a base). The alignment is that of the windows inside one word
(least-significant-digit and leading-digit alignment do not matter). `Z50.claimA_stmt` is at every step (no wait), and the compared relation is any transitive irreflexive relation. `Z50.claimB_stmt` has bounded waits
($r \ge 1$ fixed, and for each $n > N_0$ some $1 \le s \le r$), and the compared relation is $<$ on the reals.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z50

open Collatz.Buchi

/-! ## Words and windows -/

/-- The $\mathrm{bin}(n)$ of the written proof: the binary word read from the top digit (`true` is 1). There is no leading 0, and its length is
$\ell(n)$ (`(wd n).length = Nat.size n`). `wd 0 = []`. The lemmas of `UMNon` in `R3/Z01/U_MNon.lean`
(`wd_two_mul`, `wd_shift_zero`, `wd_shift_ones`, `wd_head`, etc.) are written for the same expression `(Nat.bits n).reverse`. -/
def wd (n : ℕ) : List Bool := (Nat.bits n).reverse

/-- The windows of length `b` of a word `w` (inside the word only, not cyclically), listed in the order of their starting positions.
`wins b (a :: w)` puts the first window `(a :: w).take b` and proceeds to `w` if the remaining length is at least `b`, and stops otherwise.
If `1 ≤ b`, a word of length `L` has `L + 1 - b` windows (0 if `L < b`), all of length `b`. Since the recursion is structural,
it can be computed for concrete words by the kernel with `decide` (in a trial, the base case $b = 5$ took less than a second). -/
def wins (b : ℕ) : List Bool → List (List Bool)
  | [] => []
  | a :: w => if b ≤ w.length + 1 then (a :: w).take b :: wins b w else []

/-- The $c_b(n) \in \mathbb N^{\{0,1\}^b}$ of the written proof: the number of occurrences of the window `u`. The type of windows is $\{0,1\}^b$ = `Fin b → Bool`
(`u i` is the `i`-th letter of the window from the left). For $n$ with $\ell(n) < b$ the written proof does not define $c_b$; here it is the zero tuple
(every claim is in a form where $N_0$ may be taken larger, so this extension does not affect the claims; see the note of `claimA_stmt` below).
Two numbers have equal $c_b$ if and only if their lists of windows `wins b (wd n)` are equal up to permutation (every window has length `b`). -/
def cnt (b n : ℕ) : (Fin b → Bool) → ℕ := fun u => (wins b (wd n)).count (List.ofFn u)

/-- The $\mu_b(n) = c_b(n)/(\ell(n) - b + 1)$ of the written proof (the empirical distribution). The denominator is the natural-number subtraction `(wd n).length + 1 - b`, which
equals the written proof's $\ell(n) - b + 1$ (the total number of windows) when $\ell(n) \ge b$. For $\ell(n) < b$ the denominator is 0, and by the convention of Lean
`mu b n = 0` (outside the simplex). This does not affect the claims either (see the note of `claimB_stmt`). -/
noncomputable def mu (b n : ℕ) : (Fin b → Bool) → ℝ :=
  fun u => (cnt b n u : ℝ) / (((wd n).length + 1 - b : ℕ) : ℝ)

/-! ## The simplex and the polytope of invariant measures -/

/-- The simplex $\Delta$ of the written proof: the set of probability vectors on $\{0,1\}^b$ (nonnegative coordinates with sum 1). It is the same set as Mathlib's
`stdSimplex ℝ (Fin b → Bool)` (`Mathlib/Analysis/Convex/StdSimplex.lean`), but that is deprecated since 2026-08-29
(its successor `StdSimplex` is a structure, not a set), so it is written here as a set. -/
def Splx (b : ℕ) : Set ((Fin b → Bool) → ℝ) := {p | (∀ u, 0 ≤ p u) ∧ ∑ u, p u = 1}

/-- The polytope $M_b$ of invariant measures of the written proof ($b = d + 1$): the points of $\Delta$ whose left and right marginals agree,
\[
\sum_{a \in \{0,1\}} p(a v) = \sum_{a \in \{0,1\}} p(v a) \quad (v \in \{0,1\}^{d})
\]
(the image of shift-invariant measures under the marginal of length $b$; no measure theory is used, it is written as linear conditions inside a finite-dimensional simplex). `Fin.cons a v` is the word
$a v$, and `Fin.snoc v a` is the word $v a$. Correspondence with the written proof: for $d = 0$ ($b = 1$) the condition is trivial and $M_1 = \Delta$; for $d = 1$ ($b = 2$)
both conditions $v = 0$ and $v = 1$ become $p(01) = p(10)$, and $M_2 = \{\mu \in \Delta : \mu(01) = \mu(10)\}$ (as in the written proof's statement;
the equivalences are `minv_zero_iff`, `minv_one_iff` of the module `U_BASES`). -/
def Minv (d : ℕ) : Set ((Fin (d + 1) → Bool) → ℝ) :=
  {p | p ∈ Splx (d + 1) ∧
    ∀ v : Fin d → Bool, ∑ a : Bool, p (Fin.cons a v : Fin (d + 1) → Bool) =
      ∑ a : Bool, p (Fin.snoc v a : Fin (d + 1) → Bool)}

/-! ## `Z50.claimA_stmt` (at every step, $b \le 5$) -/

/-- **`Z50.claimA_stmt`** (the statement of the written proof): for $b \in \{1,2,3,4,5\}$ and **any** transitive irreflexive relation
$\prec$ on the set of values of $c_b$ (`R y x` is $y \prec x$), there is no $N_0$ such that $c_b(T(n)) \prec c_b(n)$ for all $n > N_0$.

All hypotheses: base 2, window width $1 \le b \le 5$, at every step (no wait), $\prec$ transitive and irreflexive (nothing else). Automaticity, well-foundedness, lower bounds,
totality, and properties of functions on $c_b$ (continuity, a minimum condition, signs) are **none of them assumed**.

Differences from the written proof (reasons for equivalence): (1) the written proof's $\prec$ is a relation on the set of values of $c_b$; here it is a relation on the whole type $\mathbb N^{\{0,1\}^b}$.
A transitive irreflexive relation on the set of values extends to the whole type by relating no outside pairs (transitivity and irreflexivity are preserved), and a relation on
the whole type restricts to the set of values; so they are equivalent. (2) The extension of `cnt` for $\ell(n) < b$ (the zero tuple): the conclusion is the negation of "there is $N_0$", which
is monotone in $N_0$ (what holds for a large $N_0$ holds for a small $N_0$), so one may restrict to $N_0 \ge 2^b$, and then
$n > N_0$ and $T(n) \ge n/2$ have $\ell \ge b$, within the written proof's definition of $c_b$. -/
def claimA_stmt : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ 5 →
    ∀ R : ((Fin b → Bool) → ℕ) → ((Fin b → Bool) → ℕ) → Prop,
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n → R (cnt b (T n)) (cnt b n)

/-- A corollary of `Z50.claimA_stmt` (the parenthesis "in particular $<$ of any real-valued function $\Phi$" of the paper's statement): for any real-valued function $\Phi$ of $c_b$,
there is no $N_0$ such that $\Phi(c_b(T(n))) < \Phi(c_b(n))$ for all $n > N_0$. The hypotheses are those of `claimA_stmt` (nothing is assumed
about $\Phi$). -/
def claimA_real_stmt : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ 5 → ∀ Φ : ((Fin b → Bool) → ℕ) → ℝ,
    ¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n → Φ (cnt b (T n)) < Φ (cnt b n)

/-- A corollary of `Z50.claimA_stmt` (the parenthesis of the written proof "since $\mu_b$ and $\ell$ are functions of $c_b$, in either case (I) or (E), without a minimum condition,
signs or continuity of $\Psi$, the form at every step is contained in this"): for $b \le 5$ and any function $\Psi$ on the simplex (here a function on the whole type;
the values outside the simplex are used only for $n$ with $\ell(n) < b$), neither (I) $V = \Psi\circ\mu_b$ nor (E) $V = \ell\cdot\Psi\circ\mu_b$
has a descent at every step ($V(T(n)) < V(n)$ for $n > N_0$). Nothing is assumed about $\Psi$.
Note: $\ell$ is a function of $c_b$ only when $\ell \ge b - 1$ ($\sum_u c_b(n)(u) = \ell(n) - b + 1$). As in note (2) above,
one may restrict to $N_0 \ge 2^b$, so the wording of the written proof's parenthesis is correct. -/
def claimA_IE_stmt : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ 5 → ∀ Ψ : ((Fin b → Bool) → ℝ) → ℝ,
    (¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n → Ψ (mu b (T n)) < Ψ (mu b n)) ∧
    (¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n →
      ((wd (T n)).length : ℝ) * Ψ (mu b (T n)) < ((wd n).length : ℝ) * Ψ (mu b n))

/-! ## `Z50.claimB_stmt` (bounded waits, $b \le 2$, intensional) -/

/-- **`Z50.claimB_stmt`** (the statement of the written proof, in its corrected reading): $b = d + 1 \in \{1, 2\}$, $\Psi : \Delta \to \mathbb R$ is
continuous at each point of $M_b$ (as a function on $\Delta$), and $r \ge 1$ is fixed. There is no $N_0$ such that for all $n > N_0$ some $1 \le s \le r$ has
$\Psi(\mu_b(T^s n)) < \Psi(\mu_b(n))$.

All hypotheses: base 2, window width $b \in \{1, 2\}$, only the **intensional** form ($V = \Psi\circ\mu_b$) (the extensional (E) is outside this statement, left open in the written proof),
bounded waits ($r \ge 1$ arbitrary but fixed; $r = 1$ is every step), and the compared relation is $<$ on the reals. The only hypothesis on $\Psi$ is "at each point $p$ of $M_b$,
continuous along sequences approaching from inside $\Delta$" (`ContinuousWithinAt Ψ (Splx b) p`); the condition $\Psi(\delta_{1^b}) = \min\Psi$,
signs, lower bounds, a uniform $\delta$ and automaticity are not assumed. "Continuous $\Psi$" is a stronger hypothesis than this, and the statement with that hypothesis
follows from this statement (this statement is stronger; checked with an `example`). Here the written proof's weaker form of the hypothesis is adopted. It is not continuity of $\Psi|_{M_b}$ alone
(the first step of the proof approaches from the points $\mu_2(n)$ ($n$ even) outside $M_b$).

Differences from the written proof (reasons for equivalence): (1) the written proof's $\Psi$ is a function on $\Delta$; here it is a function on the whole type, and continuity is
from inside $\Delta$. A function on $\Delta$ can be extended to the whole type arbitrarily, and `ContinuousWithinAt Ψ (Splx b) p` depends only on the values on $\Delta$.
(2) Values outside $\Delta$ are used only at $\mu_b(m) = 0$ ($\ell(m) < b$), but the conclusion is the negation of "there is $N_0$", monotone in $N_0$,
so one may restrict to $N_0 \ge 2^{b + r}$, and then for $n > N_0$ and $s \le r$, $T^s(n) \ge n/2^s \ge 2^b$, and every value is a value at a point of
$\Delta$. Hence it is equivalent to the written proof's statement.

Contrast (in Lean, with the standard three axioms): with the map replaced by $\lfloor n/2\rfloor$, `Z50.claimB_stmt` stays true ($\mu_b$ is constant along the orbits of $2^a - 1$),
and with $2n$ it becomes false. The statement does depend on the map, but the contrast with $\lfloor n/2\rfloor$ does not distinguish it. -/
def claimB_stmt : Prop :=
  ∀ d : ℕ, d ≤ 1 →
    ∀ Ψ : ((Fin (d + 1) → Bool) → ℝ) → ℝ,
      (∀ p ∈ Minv d, ContinuousWithinAt Ψ (Splx (d + 1)) p) →
      ∀ r : ℕ, 1 ≤ r →
        ¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n →
          ∃ s : ℕ, 1 ≤ s ∧ s ≤ r ∧ Ψ (mu (d + 1) (T^[s] n)) < Ψ (mu (d + 1) n)

/-- The whole statement of `R3/Z50`: `Z50.claimA_stmt` (with its two corollaries) and `Z50.claimB_stmt`. -/
def f44_stmt : Prop := claimA_stmt ∧ claimA_real_stmt ∧ claimA_IE_stmt ∧ claimB_stmt

end Collatz.Buchi.R3.Z50
