import CollatzProof.Buchi.R3.H4.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Statements of LEXMAX, `LexMax.window_lb` and `LexMax.aff_lb*` (the best value $c^*(2,N)$ of the density of failures at every step)

(This file contains only definitions and `def <name>_stmt : Prop`, and no proofs.)

Paper: the fixing of the question, LEXMAX, `LexMax.window_lb` and `LexMax.aff_lb*` in the accompanying paper. All three go through after corrections. Correction:
the "effective exponent 0.030" in the LEXMAX part of the paper is not put into the statements. The split is aligned with the remark at the
head of `SRUp/Statements.lean`: (numerical) the table for $m \le 12$ is consistent with a computation (the geometric mean of the ratios
of consecutive minimal numbers of states of LEXMAX is 3.045, which converts to 0.031). (Heuristic) The asymptotic effective exponent is
expected to be smaller than 0.030; what can be said is only that "the extrapolation 0.030 from $m \le 7$ is doubtful as an asymptotic value".
The stronger remark "(numerical) found not to be supported for $m \le 12$" is not made. `SRUp` and `LexMax.rho_half` (`SRUp/Statements.lean`) build
on the definitions of this file (`PadRecognizedBy`, `OClass`, `cStar`, `ldens`, `LDGeR`, `UDLeR`, `HasDensR`, `oddCnt`, `tailPr`, `mgf`,
`AffRel`).

Assumptions (common): the map is `Collatz.Buchi.T` (`T n = n/2` (even), `(3n+1)/2` (odd), `T 0 = 0`). Base 2, **least-significant-digit alignment**.
Failure is **at every step** (no waiting): $E_\prec = \{n > 2 \mid \neg(T(n) \prec n)\}$ (`H4.EPrec`).

Correspondence (the claims are labelled C1 to C11):

* C1 LEXMAX 1 (transitive, irreflexive, well-founded): `lexmax_order_stmt`. Automatic (by a machine treating paddings the same way) is `lexmax_machine_stmt` of
  C4; membership in the class $\mathcal O(2,N)$ altogether: `lexmax_inO_stmt`.
* C2 LEXMAX 2 (the symmetric difference of the set of failures and $\Lambda_{m+1}$ is finite, density $\ell_{m+1}2^{-(m+1)}$): `lexmax_fail_stmt`.
* C3 LEXMAX 3 ($\ell_n 2^{-n} \le \Pr(S_n > 0) \le \rho^n$): `lexmax_tail_stmt`. A rational upper bound on $\rho$: `rho_half_stmt`.
* C4 LEXMAX 4 (number of states): `lexmax_machine_stmt`.
* C5 LEXMAX 5 (corollary): `lexmax_cor_stmt` (the paper's $\limsup$ form, $\rho$ the infimum over $\lambda$), `lexmax_cor_num_stmt` ($N^{-0.025+o(1)}$).
* C6 `LexMax.window_lb`: `window_lb_stmt` (the inequality of the paper), `window_lb_strong_stmt` (strong form: without subtracting non-primitive words).
* C7 the remark on `LexMax.window_lb` (LEXMAX is optimal within a factor $n$): `window_ratio_stmt`. Lower side of $\rho^{m+O(\log m)}$: `window_rate_stmt` (optional).
* C8 `LexMax.aff_lb1`: `aff_lb1_stmt`. C9 `LexMax.aff_lb2`: `aff_lb2_stmt` (the $\max_J$ form), `aff_lb2_explicit_stmt` (explicit form).
  C10 `LexMax.aff_lb3`: `aff_lb3_stmt` (uses `lexmax_inAff_stmt`, that LEXMAX belongs to the class).
  **The forms equivalent to the paper are in `AffPos.lean`** (a change of statement): `aff_lb1_pos_stmt`, `aff_lb2_pos_stmt`, `aff_lb2_explicit_pos_stmt`,
  `aff_lb3_pos_stmt` (relations agreeing with `AffRel` on positive pairs). C8 to C10 here are their corollaries (forms weaker than the paper, assuming a machine
  that reads also the pairs containing 0 by the formula).
* W0 (the sentence of the paper "LEXMAX belongs to the class $\mathcal P_m$") is not among the statements. It is needed for the upper side of C7's "the best
  value for the class $\mathcal P_m$ is $\rho^{m+O(\log m)}$". `window_rate_stmt` is only its lower side.
* C11 (optional, the lower-bound side): the lower bound `cstar_lower_H4_stmt` on $c^*(2,N)$ from `H4.densS_explicit_stmt`.

**Changes of formulation from the paper (before, after, reason)**:

* Machines: before (written proof): "a complete deterministic machine reading the pair word $\langle y,x\rangle$ from the least significant digit and treating all
  paddings by $(0,0)$ the same way". After: `PadRecognizedBy 2 R M` (for every `p`, `encPair 2 y x ++ replicate p (0,0)` is accepted iff `R y x`). Letters are
  `ℕ × ℕ`, and transitions on letters that are not digits are unconstrained (the same convention as `RelRecognizedBy` of `Order.lean`). Equivalent.
* The class $\mathcal O(k,N)$: before: at most $N$ states, transitive, well-founded. After: `OClass k N R` (state type in `Type`, `Fintype.card σ ≤ N`).
  Any finite machine can be moved to `Fin n`, so fixing the universe to `Type` is equivalent.
* Densities: before: $\underline d$, $\bar d$, $d$. After: `ldens` (`liminf` in `ℝ`), `LDGeR S c` (the $\varepsilon$ form equivalent to $\liminf \ge c$),
  `UDLeR S c` (equivalent to $\limsup \le c$), `HasDensR S c` (both). The bridges (`LDGeR → c ≤ ldens` etc.) are lemmas of the modules.
* $c^*(k,N)$: before: $\inf_{\prec\in\mathcal O(k,N)}\underline d(E_\prec)$. After: `cStar k N := sInf {ldens (EPrec R) | OClass k N R}`.
  For $N \ge 1$ the set is nonempty (the empty relation, 1 state). For $N = 0$, `sInf ∅ = 0` (the statements use only large $N$).
* $S_j(x)$ and $j^*$: before: $S_j = a_j\log 3 - j\log 2$, $j^* = \arg\max_{0\le j\le m}S_j$ (unique). After: comparisons are written with the natural numbers
  `3^(a_i) * 2^j < 3^(a_j) * 2^i` ($S_i < S_j$), and `jstar x m` scans from the left and updates only on a strict increase (ties do not occur).
  `oddCnt x j` is $a_j$ (counted with `Collatz.Buchi.T`; it is the same quantity as `Collatz.o` of `CollatzProof.Defs`, but that map is a different constant
  `Collatz.T`, so it is defined here on the side of `Collatz.Buchi.T`; the agreement is a lemma of the modules).
* $\ell_n$ and $\Pr(S_n > t)$: before: numbers of parity words, binomial probabilities. After: `ladderCnt n` (counts words `Fin n → Bool`, as in the written proof),
  `posCnt n`, `tailPr n t` (sums of binomial coefficients, as in the written proof). The correspondence with residue classes (Terras) is a lemma of the modules.
* $\rho$: before: $\rho = \min_{\lambda>0}\tfrac12(1.5^\lambda+0.5^\lambda) = 0.965907\ldots$. After: the statements say "for every $\lambda > 0$, $\le$
  `mgf λ ^ n`" (equivalent to the paper after taking the infimum). Of the numerical values, only `rho_half_stmt` (a rational upper bound at $\lambda = 1/2$) is
  a theorem; $0.965907\ldots$ remains numerical.
* $o(1)$: `lexmax_cor_stmt` etc. are in the order "for every $\varepsilon > 0$ there is $N_0$ such that for $N \ge N_0$".
* The domain of relations: before (written proof): the positive integers. After: `ℕ` (the machine also reads pairs containing 0), as in the earlier statements (the
  existing `RelRecognizedBy`). The upper bounds (upper sides of C4, C5, C10) are stronger for `ℕ`. Of the lower bounds, **only C11**: extending $\prec$ on the
  positive integers to `ℕ` by "$y, x \ge 1$ and $y \prec x$" needs two flags "a nonzero digit has been read" in the machine, so the states grow at most 4-fold,
  transitivity and well-foundedness are kept, and $E_\prec$ is unchanged; hence the paper's lower bound follows with $4N$ in place of $N$ (same exponent form).
  **Note**: this argument does not apply to the lower sides of C8 to C10. The extended relation agrees with no `AffRel` (`ext_not_InAff` of `AffPos.lean`). The
  forms of C8 to C10 equivalent to the paper are the `*_pos` of `AffPos.lean` (this extension is not needed there). This bridge ($N \to 4N$) is given only in
  prose and is not a statement.
* $\psi$ and $\tau$ of the class $\mathcal P_m$: before: functions on $\mathbb Z/2^m$, with $\tau$ taking values in a finite total order. After: `ℕ → ℝ` and
  `ℕ → ℕ` applied to `x % 2^m` (a finite total order embeds in `ℕ`, so this is equivalent).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Filter Topology

universe u

/-! ## 1. The class of machines and $c^*(k,N)$ -/

/-- **Recognition treating paddings the same way** (as in the written proof): for every `p`, the pair word followed by `p` letters `(0,0)` is accepted iff `R y x`. -/
def PadRecognizedBy {τ : Type*} (k : ℕ) (R : ℕ → ℕ → Prop) (M : DFA (ℕ × ℕ) τ) : Prop :=
  ∀ y x p, encPair k y x ++ List.replicate p (0, 0) ∈ M.accepts ↔ R y x

/-- **The class $\mathcal O(k,N)$** (as in the written proof): recognized by a complete deterministic machine in base `k` with least-significant-digit alignment, with at
most `N` states, treating paddings the same way, and transitive and well-founded (hence irreflexive). -/
def OClass (k N : ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : DFA (ℕ × ℕ) σ), Fintype.card σ ≤ N ∧ PadRecognizedBy k R M ∧
    (∀ x y z, R x y → R y z → R x z) ∧ WellFounded R

/-- The lower density (`liminf` in `ℝ`; `cnt S X / X` lies in `[0,1]`, so it is bounded). -/
noncomputable def ldens (S : Set ℕ) : ℝ :=
  Filter.liminf (fun X : ℕ => (cnt S X : ℝ) / (X : ℝ)) atTop

/-- "The lower density is at least `c`" (a form equivalent to $\liminf \ge c$). -/
def LDGeR (S : Set ℕ) (c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → (c - δ) * (X : ℝ) ≤ (cnt S X : ℝ)

/-- "The upper density is at most `c`" (a form equivalent to $\limsup \le c$). -/
def UDLeR (S : Set ℕ) (c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → (cnt S X : ℝ) ≤ (c + δ) * (X : ℝ)

/-- The density is `c`. -/
def HasDensR (S : Set ℕ) (c : ℝ) : Prop := LDGeR S c ∧ UDLeR S c

/-- **$c^*(k,N)$** (as in the written proof): the infimum of $\underline d(E_\prec)$ over the class $\mathcal O(k,N)$. -/
noncomputable def cStar (k N : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ R : ℕ → ℕ → Prop, OClass k N R ∧ ldens (EPrec R) = d}

/-! ## 2. Parity sequences and quantities of the walk -/

/-- $a_j(x)$: the number of odd steps among the first `j` steps (counted with `Collatz.Buchi.T`). -/
def oddCnt (x j : ℕ) : ℕ := ((Finset.range j).filter (fun i => T^[i] x % 2 = 1)).card

/-- $j^*(x) = \arg\max_{0 \le j \le m}S_j(x)$. $S_i < S_j \iff 3^{a_i}2^j < 3^{a_j}2^i$. Scans from the left and updates only on a strict increase. -/
def jstar (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if 3 ^ oddCnt x (jstar x m) * 2 ^ (m + 1) < 3 ^ oddCnt x (m + 1) * 2 ^ (jstar x m) then m + 1
    else jstar x m

/-- The key of LEXMAX, $\kappa_m(x) = (T^{j^*(x)}(x),\ j^*(x))$. -/
def key (m x : ℕ) : ℕ × ℕ := (T^[jstar x m] x, jstar x m)

/-- **The order of LEXMAX** $\prec_m$: $y \prec_m x \iff \kappa_m(y) <_{\mathrm{lex}} \kappa_m(x)$. -/
def lexRel (m : ℕ) (y x : ℕ) : Prop :=
  (key m y).1 < (key m x).1 ∨ ((key m y).1 = (key m x).1 ∧ (key m y).2 < (key m x).2)

/-- $\Lambda_n = \{x \ge 1 \mid S_n(x) > S_i(x)\ (0 \le i < n)\}$ (the written proof uses $n = m+1$). -/
def Lam (n : ℕ) : Set ℕ :=
  {x | 1 ≤ x ∧ ∀ i, i < n → 3 ^ oddCnt x i * 2 ^ n < 3 ^ oddCnt x n * 2 ^ i}

/-- The number of 1s among the first `i` letters of the word `w`. -/
def pre1 {n : ℕ} (w : Fin n → Bool) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => (j : ℕ) < i ∧ w j = true)).card

/-- **$\ell_n$**: the number of parity words of length `n` whose last time is a strict record ($S_n > S_i$, $0 \le i < n$). -/
def ladderCnt (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Bool =>
    ∀ i, i < n → 3 ^ pre1 w i * 2 ^ n < 3 ^ pre1 w n * 2 ^ i)).card

/-- $2^n\Pr(S_n > 0)$: the number of words of length `n` whose number `a` of 1s satisfies $3^a > 2^n$. -/
def posCnt (n : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (n + 1), if 2 ^ n < 3 ^ a then n.choose a else 0

/-- $\Pr(S_n > t)$ ($S_n = a\log 3 - n\log 2$, $a \sim \mathrm{Bin}(n, 1/2)$). $S_n > t \iff 2^n e^t < 3^a$. -/
noncomputable def tailPr (n : ℕ) (t : ℝ) : ℝ :=
  (∑ a ∈ Finset.range (n + 1), if (2 : ℝ) ^ n * Real.exp t < (3 : ℝ) ^ a then (n.choose a : ℝ) else 0) /
    (2 : ℝ) ^ n

/-- The moment generating function of one step, $\tfrac12(1.5^\lambda + 0.5^\lambda) = \mathbb E e^{\lambda X}$. $\rho = \min_{\lambda > 0}$ `mgf λ`. -/
noncomputable def mgf (l : ℝ) : ℝ := ((3 / 2 : ℝ) ^ l + (1 / 2 : ℝ) ^ l) / 2

/-- The upper bound on the number of states in the written proof, $\tfrac13(4^m - 1) + \binom{m+2}{2}^2(3^{m+1} + 2^m + 7)$. -/
def lexBound (m : ℕ) : ℕ := (4 ^ m - 1) / 3 + (Nat.choose (m + 2) 2) ^ 2 * (3 ^ (m + 1) + 2 ^ m + 7)

/-! ## 3. LEXMAX (as in the written proof) -/

/-- **C1** (first half of LEXMAX 1): $\prec_m$ is transitive, irreflexive and well-founded (pullback of the lex order on $\mathbb N \times \{0..m\}$). -/
def lexmax_order_stmt : Prop :=
  ∀ m : ℕ, (∀ x y z, lexRel m x y → lexRel m y z → lexRel m x z) ∧ (∀ x, ¬ lexRel m x x) ∧
    WellFounded (lexRel m)

/-- **C4** (LEXMAX 4, and "automatic in base 2 with least-significant-digit alignment" of LEXMAX 1): $m \ge 1$. There is a complete deterministic machine
recognizing $\prec_m$, treating paddings the same way, with at most $\tfrac13(4^m-1) + \binom{m+2}{2}^2(3^{m+1}+2^m+7)$ states
(the written proof says "the number of states of the minimal machine $N_m \le$"; the minimal number of states is at most that of any machine, so this is equivalent). -/
def lexmax_machine_stmt : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ (σ : Type) (_ : Fintype σ) (M : DFA (ℕ × ℕ) σ),
    Fintype.card σ ≤ lexBound m ∧ PadRecognizedBy 2 (lexRel m) M

/-- **C1 and C4 combined**: if $m \ge 1$, then $\prec_m \in \mathcal O(2, \texttt{lexBound}\ m)$. -/
def lexmax_inO_stmt : Prop :=
  ∀ m : ℕ, 1 ≤ m → OClass 2 (lexBound m) (lexRel m)

/-- **C2** (LEXMAX 2): $m \ge 1$. The symmetric difference of $E_{\prec_m}$ and $\Lambda_{m+1}$ is finite, and $d(E_{\prec_m}) = \ell_{m+1}2^{-(m+1)}$. -/
def lexmax_fail_stmt : Prop :=
  ∀ m : ℕ, 1 ≤ m → (symmDiff (EPrec (lexRel m)) (Lam (m + 1))).Finite ∧
    HasDensR (EPrec (lexRel m)) ((ladderCnt (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1))

/-- **C3** (LEXMAX 3): for $n \ge 1$, $\ell_n2^{-n} \le \Pr(S_n > 0)$, and for every $\lambda > 0$,
$\Pr(S_n > 0) \le (\tfrac12(1.5^\lambda + 0.5^\lambda))^n$ (Chernoff; taking the infimum over $\lambda$ gives $\le \rho^n$ of the written proof). -/
def lexmax_tail_stmt : Prop :=
  ∀ n : ℕ, 1 ≤ n → (ladderCnt n : ℝ) / (2 : ℝ) ^ n ≤ tailPr n 0 ∧
    ∀ l : ℝ, 0 < l → tailPr n 0 ≤ mgf l ^ n

/-- **The numerical value in C3** (a rational upper bound, in a form provable by `norm_num`): at $\lambda = 1/2$,
$\tfrac12(\sqrt{1.5}+\sqrt{0.5}) = (\sqrt6+\sqrt2)/4 < 0.96593$, and its 20th power is less than $1/2$
($\log_4(1/\text{mgf}(1/2)) > 1/40 = 0.025$). $\rho = 0.965907\ldots$ itself remains numerical. -/
def rho_half_stmt : Prop :=
  mgf (1 / 2) < 96593 / 100000 ∧ mgf (1 / 2) ^ 20 < 1 / 2

/-- **C5** (LEXMAX 5, the form of the written proof): for every $\lambda > 0$ and $\varepsilon > 0$ there is $N_0$ such that for $N \ge N_0$,
$c^*(2,N) \le N^{\log_4 \mathrm{mgf}(\lambda) + \varepsilon}$. Taking the infimum over $\lambda$ gives the written proof's
$\limsup_N \log c^*(2,N)/\log N \le -\log(1/\rho)/\log 4$. -/
def lexmax_cor_stmt : Prop :=
  ∀ l : ℝ, 0 < l → ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    cStar 2 N ≤ (N : ℝ) ^ (Real.logb 4 (mgf l) + ε)

/-- **C5** (the written proof's "that is, $c^*(2,N) \le N^{-0.025+o(1)}$"): for every $\varepsilon > 0$ there is $N_0$ such that for $N \ge N_0$,
$c^*(2,N) \le N^{-1/40 + \varepsilon}$. -/
def lexmax_cor_num_stmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → cStar 2 N ≤ (N : ℝ) ^ (-(1 / 40 : ℝ) + ε)

/-! ## 4. `LexMax.window_lb` (as in the written proof) -/

/-- Monotonicity for the class $\mathcal P_m$: for positive integers $y, x$, $y \prec x \Rightarrow \Phi(y) \le \Phi(x)$, where
$\Phi(x) = \log x + \psi(x \bmod 2^m) + \eta(x)$ (on the positive integers, as in the written proof; the values at 0 are unconstrained).
$\prec$ is **an arbitrary relation**; automaticity, transitivity and well-foundedness are not needed. -/
def PotMono (m : ℕ) (ψ η : ℕ → ℝ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ y x, 1 ≤ y → 1 ≤ x → R y x → Real.log y + ψ (y % 2 ^ m) + η y ≤ Real.log x + ψ (x % 2 ^ m) + η x

/-- **C6** (`LexMax.window_lb`, the inequality of the written proof): $m \ge 1$, $n = m+1$, $\eta \to 0$, and $\prec$ an arbitrary relation monotone for $\Phi$.
There are a set $\mathcal F$ of classes modulo $2^n$ and $B$ such that for $x > B$ with $x \bmod 2^n \in \mathcal F$ we have $x \in E_\prec$;
$\underline d(E_\prec) \ge \lvert\mathcal F\rvert/2^n$ and $\lvert\mathcal F\rvert/2^n \ge \tfrac1n(\Pr(S_n > 0) - 2^{\lfloor n/2\rfloor+1-n})$. -/
def window_lb_stmt : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ ψ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) → ∀ R : ℕ → ℕ → Prop, PotMono m ψ η R →
    ∃ (F : Finset ℕ) (B : ℕ), (∀ r ∈ F, r < 2 ^ (m + 1)) ∧
      (∀ x, B < x → x % 2 ^ (m + 1) ∈ F → x ∈ EPrec R) ∧
      LDGeR (EPrec R) ((F.card : ℝ) / (2 : ℝ) ^ (m + 1)) ∧
      (1 / ((m : ℝ) + 1)) * (tailPr (m + 1) 0 - (2 : ℝ) ^ ((m + 1) / 2 + 1) / (2 : ℝ) ^ (m + 1)) ≤
        (F.card : ℝ) / (2 : ℝ) ^ (m + 1)

/-- **Strong form of C6** (instead of necklaces, counting "every positive word has a rotation in $\mathcal F$, and each element of $\mathcal F$
is a rotation of at most $n$ words" gives $n\lvert\mathcal F\rvert \ge 2^n\Pr(S_n > 0)$ without subtracting non-primitive words). Contains `window_lb_stmt`. -/
def window_lb_strong_stmt : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ ψ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) → ∀ R : ℕ → ℕ → Prop, PotMono m ψ η R →
    ∃ (F : Finset ℕ) (B : ℕ), (∀ r ∈ F, r < 2 ^ (m + 1)) ∧
      (∀ x, B < x → x % 2 ^ (m + 1) ∈ F → x ∈ EPrec R) ∧
      posCnt (m + 1) ≤ (m + 1) * F.card

/-- **C7** (the remark on `LexMax.window_lb`, "LEXMAX is optimal within a factor $n$"): $m \ge 1$, $n = m+1$. For every $\prec$ of the class $\mathcal P_m$,
$\ell_n2^{-n} \le n\,\underline d(E_\prec)$ (the density of LEXMAX is $\ell_n2^{-n}$ by C2). This is not shown by the necklace form, but it follows as stated
from the strong form `window_lb_strong_stmt`. -/
def window_ratio_stmt : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ ψ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) → ∀ R : ℕ → ℕ → Prop, PotMono m ψ η R →
    (ladderCnt (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1) ≤ ((m : ℝ) + 1) * ldens (EPrec R)

/-- $\rho$ itself: $\inf_{\lambda > 0}\mathrm{mgf}(\lambda)$. -/
noncomputable def rhoStar : ℝ := sInf (mgf '' Set.Ioi 0)

/-- **The lower side of C7** (optional; the lower side of the written proof's "the best value for the class $\mathcal P_m$ is $\rho^{m+O(\log m)}$", in the corrected
form): there is $C > 0$ such that for every $n \ge 1$, $\rho^n \le C(n+1)\Pr(S_n > 0)$. Uses $\rho = 2^{-c}$ (`LexMax.rho_half`). -/
def window_rate_stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → rhoStar ^ n ≤ C * ((n : ℝ) + 1) * tailPr n 0

/-! ## 5. `LexMax.aff_lb*` (as in the written proof) -/

/-- The relations of the class $\mathcal P^{\mathrm{aff}}$: $\Phi(x) = \alpha_{x \bmod 2^m}x + \beta_{x \bmod 2^m}$,
$y \prec x \iff (\Phi(y), \tau(y)) <_{\mathrm{lex}} (\Phi(x), \tau(x))$ ($\tau$ takes values in $\mathbb N$ on the classes, instead of a finite total order). -/
def AffRel (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ) (y x : ℕ) : Prop :=
  α (y % 2 ^ m) * y + β (y % 2 ^ m) < α (x % 2 ^ m) * x + β (x % 2 ^ m) ∨
    (α (y % 2 ^ m) * y + β (y % 2 ^ m) = α (x % 2 ^ m) * x + β (x % 2 ^ m) ∧
      τ (y % 2 ^ m) < τ (x % 2 ^ m))

/-- Positive coefficients: $\alpha\colon \mathbb Z/2^m \to \mathbb R_{>0}$. -/
def AffPos (m : ℕ) (α : ℕ → ℝ) : Prop := ∀ r, r < 2 ^ m → 0 < α r

/-- The relation belongs to the class $\mathcal P^{\mathrm{aff}}$ (the window `m` is arbitrary). -/
def InAff (R : ℕ → ℕ → Prop) : Prop :=
  ∃ (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ), AffPos m α ∧ ∀ y x, R y x ↔ AffRel m α β τ y x

/-- **C8** (`LexMax.aff_lb1`): if $\prec \in \mathcal P^{\mathrm{aff}}$ is recognized by a deterministic machine with $N$ states (reading from the least significant
digit), then for every pair of classes $\alpha_s/\alpha_r \in \mathbb Q$ and $\log\alpha_s - \log\alpha_r \le \log(N+2)$ ($B \le \log(N+2)$). The machine
is `RelRecognizedBy`, which asks only about the minimal pair words (a weaker hypothesis than a machine treating paddings the same way; the separating words can
be taken with $(y',x') \ne (0,0)$, so the argument works with either definition). -/
def aff_lb1_stmt : Prop :=
  ∀ (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ), AffPos m α →
    ∀ {σ : Type u} [Fintype σ] (M : DFA (ℕ × ℕ) σ), RelRecognizedBy 2 (AffRel m α β τ) M →
      ∀ r s, r < 2 ^ m → s < 2 ^ m →
        (∃ q : ℚ, α s / α r = (q : ℝ)) ∧
          Real.log (α s) - Real.log (α r) ≤ Real.log ((Fintype.card σ : ℝ) + 2)

/-- **C9** (the first half of `LexMax.aff_lb2`): under the same hypotheses, for every $J \ge 1$, $\underline d(E_\prec) \ge \tfrac1J\Pr(S_J > \log(N+2))$
(the written proof takes $\max_J$). The written proof writes $d(E_\prec)$ (apart from finitely many elements, the set of failures is a union of classes modulo $2^{m+1}$, so the
density exists). The statement has only the lower density (the content of the claim is a lower bound). -/
def aff_lb2_stmt : Prop :=
  ∀ (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ), AffPos m α →
    ∀ {σ : Type u} [Fintype σ] (M : DFA (ℕ × ℕ) σ), RelRecognizedBy 2 (AffRel m α β τ) M →
      ∀ J : ℕ, 1 ≤ J →
        LDGeR (EPrec (AffRel m α β τ)) (tailPr J (Real.log ((Fintype.card σ : ℝ) + 2)) / (J : ℝ))

/-- **C9** (the explicit form of `LexMax.aff_lb2`): under the same hypotheses,
$\underline d(E_\prec) \ge (N+2)^{-1.0073}/(37(7.7\log(N+2) + 17.4)^2)$ (the constants as in the written proof; shown by the corrected derivation). -/
def aff_lb2_explicit_stmt : Prop :=
  ∀ (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ), AffPos m α →
    ∀ {σ : Type u} [Fintype σ] (M : DFA (ℕ × ℕ) σ), RelRecognizedBy 2 (AffRel m α β τ) M →
      LDGeR (EPrec (AffRel m α β τ))
        (((Fintype.card σ : ℝ) + 2) ^ (-(10073 / 10000 : ℝ)) /
          (37 * (77 / 10 * Real.log ((Fintype.card σ : ℝ) + 2) + 87 / 5) ^ 2))

/-- $c^*_{\mathrm{aff}}(k,N)$: the infimum of $\underline d(E_\prec)$ over the class $\mathcal O(k,N) \cap \mathcal P^{\mathrm{aff}}$
(the written proof's "the best value restricted to this class"; the convention on machines is aligned with `OClass`, as for $c^*$). For $N \ge 2$ the set is nonempty
(`(<)` belongs, with $m = 0$ and 2 states). For $N = 1$ it is empty (`sInf ∅ = 0`). The "$N \ge 163$" (LEXMAX) used by the proof of `aff_lb3_stmt` is
a sufficient condition. The form equivalent to the written proof is `cStarAffPos` of `AffPos.lean`. -/
noncomputable def cStarAff (k N : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ R : ℕ → ℕ → Prop, OClass k N R ∧ InAff R ∧ ldens (EPrec R) = d}

/-- **A part of C10**: LEXMAX belongs to the class $\mathcal P^{\mathrm{aff}}$ ($\alpha_r = 3^{a}/2^{j^*}$, $\beta_r = c/2^{j^*}$, $\tau = j^*$). -/
def lexmax_inAff_stmt : Prop := ∀ m : ℕ, InAff (lexRel m)

/-- **C10** (`LexMax.aff_lb3`): $N^{-1.0073-o(1)} \le c^*_{\mathrm{aff}}(2,N) \le N^{-0.025+o(1)}$ (both
in the order "for every $\varepsilon > 0$ there is $N_0$"). -/
def aff_lb3_stmt : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (N : ℝ) ^ (-(10073 / 10000 : ℝ) - ε) ≤ cStarAff 2 N) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → cStarAff 2 N ≤ (N : ℝ) ^ (-(1 / 40 : ℝ) + ε))

/-! ## 6. The lower-bound side (optional) -/

/-- **C11** (optional; a corollary of `H4.densS_explicit_stmt`): for $N \ge 1$, $c^*(2,N) \ge 2^{-(2f+2)}$, $f = $ `fLow 2 N`.
Weaker than the written proof's $2^{-16N-4}$ (a corollary of `H4.densS`, proof sketch), but an unconditional lower bound paired with the upper bounds of this file. -/
def cstar_lower_H4_stmt : Prop :=
  ∀ N : ℕ, 1 ≤ N → 1 / (2 : ℝ) ^ (2 * fLow 2 N + 2) ≤ cStar 2 N

end Collatz.Buchi.R3.LexMax
