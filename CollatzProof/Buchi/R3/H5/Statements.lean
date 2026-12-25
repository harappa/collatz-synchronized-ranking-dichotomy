/-
Lean statements for H5 (the part that does not depend on external theorems).

The statements follow the written proofs of Theorem `H5.cnt`, Corollary `H5.opt*` and Theorem `OddNL.oddNL`.




Orientation convention (the same as for the existing `RelRecognizedBy`, `autoWF_all`, `R3.F12`): Lean's `R y x` means "`y` is below `x`",
that is, $R(x, y)$ of the written proof ("$y \prec x$") is Lean's `R y x`. Automaticity is the existing `RelRecognizedBy k R N`
(`encPair` reading from the lowest digit; the pair word of minimal length with the shorter side padded with 0). Transitivity and well-foundedness are imposed on `ℕ`
(the conventions of `def:automatic` and of the main theorem of the accompanying paper; the written proof uses relations on the positive integers and the blank filler $\square$).

**Difference from the conventions of the written proof (an equivalent claim, not shown in Lean)**: if a relation of the written proof (on the positive integers, padded with $\square$) is extended to `ℕ`
by making it false on pairs containing 0, transitivity and well-foundedness are preserved, and there is an automaton with 0-padding (determinize an automaton that nondeterministically guesses
where $\square$ begins; closure properties of regular languages). Conversely, restricting an `R` of the Lean form to the positive integers satisfies the hypotheses of the written proof.
The written proof goes through with 0-padding as it is, so the Lean statements are written with 0-padding.
Every number counted in $F^{(k)}_R(n)$ is $\ge k^{n-1} \ge 1$, and the orbit values are $> B \ge 0$, so the values of `R` at 0 play no role.

This file has no `sorry` and no new axiom. It contains only definitions and statements (`*_stmt`).
-/
import CollatzProof.Buchi.Order
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.LiminfLimsup

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi

/-! ## Definitions (correspondence with the definitions of the written proof) -/

/-- $k_n := \min\{j \ge 0 : 3^j \ge 2^n\}$ of the written proof. `Nat.clog 3 m` is the least $j$ with $m \le 3^j$. -/
def kn (n : ℕ) : ℕ := Nat.clog 3 (2 ^ n)

/-- "$z$ has $n$ digits in base $k$ and fails the $n$-step test" of the written proof (the condition defining the set $F^{(k)}_R(n)$):
$k^{n-1} \le z < k^n$, $T^t(z) > B$ ($0 \le t \le n$), $\neg R(z, T^t z)$ ($1 \le t \le n$; in Lean
`¬ R (T^[t] z) z`). The cutoff $B \ge 0$ of the written proof may be real, but $x > B$ is the same as $x > \lfloor B\rfloor$, so
natural numbers suffice. -/
def FailsTest (k B : ℕ) (R : ℕ → ℕ → Prop) (n z : ℕ) : Prop :=
  k ^ (n - 1) ≤ z ∧ z < k ^ n ∧ (∀ t, t ≤ n → B < T^[t] z) ∧
    ∀ t, 1 ≤ t → t ≤ n → ¬ R (T^[t] z) z

/-- $F^{(k)}_R(n)$ of the written proof (a count; the set lies in $[k^{n-1}, k^n)$, hence is finite). -/
noncomputable def FCount (k B : ℕ) (R : ℕ → ℕ → Prop) (n : ℕ) : ℕ :=
  Set.ncard {z | FailsTest k B R n z}

/-- $h := H_2(1/\log_2 3) = 0.94995\ldots$ of the written proof (binary entropy). Mathlib's `Real.binEntropy` is in
natural-log form $-p\ln p - (1-p)\ln(1-p)$, so it is divided by $\ln 2$. $1/\log_2 3 = \ln 2/\ln 3$. -/
noncomputable def hEnt : ℝ := Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2

/-- The sequence $n^{-1}\log_2(1 + F^{(k)}_R(n))$ of Corollary `H5.opt*` (c). -/
noncomputable def rate (k B : ℕ) (R : ℕ → ℕ → Prop) (n : ℕ) : ℝ :=
  Real.logb 2 (1 + (FCount k B R n : ℝ)) / n

/-! ## Statement: Theorem `H5.cnt` -/

/-- **Theorem `H5.cnt`**. The base $k \ge 2$ is even. $R$ is $k$-automatic with least-significant-digit alignment (a DFA with $q$ states;
in Lean an `N` whose states are a finite type `τ`), transitive and well-founded. Irreflexivity is not assumed (it follows from well-foundedness). Cutoff $B \ge 0$.
Then there are integers $C, d, T_0$ (depending on $k$, the automaton, $R$, $B$) such that for every $T_* \ge T_0$ there is $n$ with
$T_* \le n \le T_* + C$ and $(k/2)^n\binom n{k_n} \le n^d F^{(k)}_R(n)$.

- $C, d, T_0$ of the written proof are integers. $C, T_0 \ge 0$ suffice, and enlarging $d$ does not weaken the conclusion, so they are written in `ℕ` (equivalent).
- $k$ is even, so $(k/2)^n$ is an integer, and `(k / 2) ^ n` equals the value of the written proof.
- Order of quantifiers: `∃ C d T0` after `∀ B` ("depending on $k$, the automaton, $R$, $B$" of the written proof). -/
def cnt_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, ∃ C d T0 : ℕ, ∀ Ts : ℕ, T0 ≤ Ts → ∃ n, Ts ≤ n ∧ n ≤ Ts + C ∧
        (k / 2) ^ n * n.choose (kn n) ≤ n ^ d * FCount k B R n

/-! ## Statement: Corollary `H5.opt*` -/

/-- **Corollary `H5.opt*` (a)**. The base $k \ge 2$ is even. $R_<(x, y) :\iff y < x$ (in Lean `(· < ·)`; `y < x` means
"`y` is below `x`") is $k$-automatic with least-significant-digit alignment (the existing `ltDFA`), transitive and well-founded.
(The written proof states it in the context of even bases. The existing `lt_relRecognized` holds for every $k \ge 2$.) -/
def optA_stmt : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k →
    RelRecognizedBy k (· < ·) ltDFA ∧ (∀ x y z : ℕ, x < y → y < z → x < z) ∧
      WellFounded (· < · : ℕ → ℕ → Prop)

/-- **Corollary `H5.opt*` (b)**. The base $k \ge 2$ is even. For every $B \ge 0$ and $n \ge 200$,
$F^{(k)}_<(n) \le 5\bigl((k/2)^n + 1\bigr)\binom n{k_n}$. -/
def optB_stmt : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k → ∀ B n : ℕ, 200 ≤ n →
    FCount k B (· < ·) n ≤ 5 * ((k / 2) ^ n + 1) * n.choose (kn n)

/-- **Corollary `H5.opt*` (c), first half**. For every $R$ in the class of `H5.cnt` (the base $k \ge 2$ is even; least-significant-digit alignment, $k$-automatic, transitive,
well-founded; cutoff $B$), $\limsup_n n^{-1}\log_2(1 + F^{(k)}_R(n)) \ge \log_2(k/2) + h$.

`Filter.limsup` is the value in the conditionally complete lattice `ℝ`. The sequence is bounded, $0 \le$ `rate` $\le \log_2(1 + k^n)/n$, so
this `limsup` agrees with the limit superior of the written proof (the default value for unbounded sequences plays no role). The lemma
`limsup_ge_of_frequently` reduces it to the form "for every $\varepsilon > 0$, $\ge c - \varepsilon$ for infinitely many $n$".
-/
def optC_lower_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, Real.logb 2 ((k : ℝ) / 2) + hEnt ≤ Filter.limsup (rate k B R) Filter.atTop

/-- **Corollary `H5.opt*` (c), second half** ("equality for $R_<$"). The base $k \ge 2$ is even; for every $B \ge 0$,
$\limsup_n n^{-1}\log_2(1 + F^{(k)}_<(n)) = \log_2(k/2) + h$. -/
def optC_eq_stmt : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k → ∀ B : ℕ,
    Filter.limsup (rate k B (· < ·)) Filter.atTop = Real.logb 2 ((k : ℝ) / 2) + hEnt

/-- **Remark (fraction of failing seeds), upper side** (a remark of the written proof; the proof is from (b)). For $R_<$ and every $n \ge 200$,
$F^{(k)}_<(n)/(k^n - k^{n-1}) \le 2^{-(1-h)n + O(1)}$. $O(1)$ is read as a constant independent of $n$ and $B$ (it may depend on $k$).
**Optional** (a remark, not a theorem). -/
def noteFracUpper_stmt : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k → ∃ C : ℝ, ∀ B n : ℕ, 200 ≤ n →
    (FCount k B (· < ·) n : ℝ) ≤
      (2 : ℝ) ^ (-(1 - hEnt) * n + C) * ((k : ℝ) ^ n - (k : ℝ) ^ (n - 1))

/-- **Remark (fraction of failing seeds), lower side**. For every $R$ in the class of `H5.cnt`, at the $n$ that `H5.cnt` gives in each band,
the fraction is at least $2^{-(1-h)n - O(\log n)}$. "The $n$ given by `H5.cnt`" is read as "an $n$ that exists in each band", and
$O(\log n)$ is written as $D\log_2 n$ ($D$ independent of $n$). **Optional**. -/
def noteFracLower_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, ∃ C : ℕ, ∃ D : ℝ, ∃ T0 : ℕ, ∀ Ts : ℕ, T0 ≤ Ts → ∃ n, Ts ≤ n ∧ n ≤ Ts + C ∧
        (2 : ℝ) ^ (-(1 - hEnt) * n - D * Real.logb 2 n) * ((k : ℝ) ^ n - (k : ℝ) ^ (n - 1)) ≤
          (FCount k B R n : ℝ)

/-! ## Draft statement: Theorem `OddNL.oddNL` (not implemented in this module) -/

/-- The condition $M_{\mathrm{cov}}$ of the written proof: the subset sums of $\{U^i : 0 \le i < M\}$ cover every residue modulo $2^\kappa$. -/
def CoversBy (U κ M : ℕ) : Prop :=
  ∀ r, r < 2 ^ κ → ∃ S ⊆ Finset.range M, (∑ i ∈ S, U ^ i) % 2 ^ κ = r

/-- **Draft 1 of the form of the hypothesis (the form of the corollary of `OddNL.coverL`)**. The corollary of Lemma `OddNL.coverL` "for $\kappa \ge 2$,
$M_{\mathrm{cov}}(U, \kappa) = O_U(\kappa\log\kappa)$" (the form actually used in step 7 of `OddNL.oddNL`). $\log\kappa$ is
replaced by $\lfloor\log_2\kappa\rfloor + 1$ (absorbed into the constant $C_U$; equivalent). Covering is monotone in $M$, so
it is written as "for every $M \ge C\kappa(\lfloor\log_2\kappa\rfloor+1)$".

**Remark**: `OddNL.coverL` has a self-contained proof (Hölder's inequality and counting of base-$U$ digits),
and Eberhard–Varjú is cited only as the source of the argument and is not used in the logic. Hence `OddNL.oddNL`
does not depend on external theorems. This hypothesis is placed as an entry point in case the formalization of `OddNL.coverL` is postponed. -/
def HypCoverL : Prop :=
  ∀ U : ℕ, Odd U → 3 ≤ U → ∃ C : ℕ, ∀ κ M : ℕ, 2 ≤ κ →
    C * κ * (Nat.log 2 κ + 1) ≤ M → CoversBy U κ M

/-! **Draft 2 of the form of the hypothesis (the form quoting Lemma 4.1 of Eberhard–Varjú, `HypEV41`) has been removed**.
The form as written is false for $a = 1$, as checked in Lean (`¬ HypEV41`: the subset sums become $\lvert S\rvert$,
so the values fall into only $n+1$ residues). A statement with a false hypothesis is vacuously true. `OddNL.oddNL` does not depend on external theorems
(it is complete with `OddNL.coverL`), so a form with an external theorem as hypothesis is not needed. Draft 1, `HypCoverL`, is true
(by the written proof of `OddNL.coverL`). -/

/-- **Theorem `OddNL.oddNL`**. The base $k \ge 3$ is odd. $R$ is $k$-automatic with least-significant-digit alignment, transitive and well-founded
(irreflexivity is not assumed). Cutoff $B \ge 0$. Then there are constants $N_0, C_0, c_1 > 0$ (depending on $R$, the automaton, $B$, $k$)
such that for every $N \ge N_0$ there are $z$, $r$ with $\lvert\ell_k(z) - N\rvert \le C_0$, $r \ge c_1N/\log N$,
$T^t(z) > B$ ($0 \le t \le r$), and $\neg R(z, T^d z)$ ($1 \le d \le r$).
$\log$ is read as the natural logarithm (a change of base is absorbed into $c_1$). One can take $N_0 \ge 2$, so $\log N > 0$.
The components of `encPair k y x` are in the order ($y$'s digit, $x$'s digit), swapped relative to $\langle x, y\rangle_\downarrow$ of the written proof ($x$ first).
Swapping the alphabet preserves automaticity, so this is equivalent. -/
def oddNL_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 3 ≤ k → Odd k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, ∃ N0 C0 : ℕ, ∃ c1 : ℝ, 0 < c1 ∧ ∀ Nw : ℕ, N0 ≤ Nw → ∃ z r : ℕ,
        (Nat.digits k z).length ≤ Nw + C0 ∧ Nw ≤ (Nat.digits k z).length + C0 ∧
        c1 * Nw / Real.log Nw ≤ r ∧ (∀ t, t ≤ r → B < T^[t] z) ∧
        ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] z) z

/-- **Draft form of `OddNL.oddNL` with the hypothesis placed outside**. `OddNL.oddNL` under the hypothesis `HypCoverL` of Draft 1.
The written proof (steps 0–7) uses from `OddNL.coverL` only $M_{\mathrm{cov}}(U, \kappa) \le C_U\kappa\log\kappa$ in step 7
($U = k^{\ell_b}$ is odd and $\ge 3$), so this form was expected to suffice. `oddNL_stmt` was later proved without hypotheses
(`R3/OddNL/Main.lean`), so this implication now follows trivially from `oddNL`. -/
def oddNL_ofCover_stmt.{u} : Prop := HypCoverL → oddNL_stmt.{u}

end Collatz.Buchi.R3.H5
