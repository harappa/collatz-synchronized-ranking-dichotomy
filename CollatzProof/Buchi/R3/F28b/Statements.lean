import CollatzProof.Buchi.R3.TransCh.Statements
import Mathlib.Algebra.Order.Round

/-!
# Statements for the method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`)

No proofs are written here (only the statements and the definitions they need).

Notation: `R y x` means `y ≺ x`. `T` is `Collatz.Buchi.T` (`LemmaB.lean`, `T 0 = 0`).
The base definitions are used as they are (not redefined):
`TransCh.FD`, `TransCh.IsChain`, `TransCh.Good`, `TransCh.ChainSparse`, `TransCh.SelfAvoid` from `R3/TransCh/Statements.lean`,
and `Y2U.Barrier`, `Y2U.FirstLong` from `R3/Y2U/Statements.lean`.
$D$ is a natural number (as in the base definitions).

This file does not depend on the files for theorem `F28a.transChM_stmt` (the number of transitions $\tau_t(x)$ etc.):
the number of transitions `transCount` and the transition sparsity `TransSparse` are defined here (word for word as the definitions in
theorem `F28a.transChM_stmt` in the written proof; an equivalent definition elsewhere would be linked to these by an equivalence lemma).

External inputs: none (the Terras bijection and the Dirichlet pigeonhole argument are proved in the written proof; lemma `F28a.win_stmt` is
`TransCh.firstLong_win` from the base definitions). Matveev's theorem is not used.

Assumptions, stated each time: only the barrier theorems (`F28b.rbBar`, the second half of `F28b.dicho*` (a)) involve an order; there `≺` is transitive,
well-founded and descends at every step (`T n ≺ n` for `n > 2`, no waiting; `Y2U.Barrier`). Irreflexivity is not assumed.
Neither automaticity of `≺` nor automaticity of the cells is assumed. The cells (run-bounded, chain-sparse, good relations) are not assumed to be contained in
`≺`. The bases are 2 and 3 mixed (classes are identified up to powers of 2, the window ratio is $3/2$); no base of an automatic relation occurs.
Digit alignment is not used. Widths are not used; counting uses chain sparsity and run-boundedness.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

open Collatz.Buchi

/-! ## Notation -/

/-- $\vartheta := \log_2 3$ (distinct from $\theta = \log_3 2$ used elsewhere). -/
noncomputable def vartheta : ℝ := Real.logb 2 3

/-- $c_1 := \vartheta - 1 = \log_2(3/2)$. -/
noncomputable def c1 : ℝ := vartheta - 1

/-- $c_2 := 2 - \vartheta = \log_2(4/3)$ ($c_1 + c_2 = 1$, $c_2 < 1/2 < c_1$). -/
noncomputable def c2 : ℝ := 2 - vartheta

/-- $\lVert x\rVert$ (the distance to the nearest integer). `round` is Mathlib's nearest integer (half-integers round up).
For every integer `n`, `distZ x ≤ |x - n|` (Mathlib's `round_le`), so this equals $\min_n\lvert x - n\rvert$ in the written proof. -/
noncomputable def distZ (x : ℝ) : ℝ := |x - round x|

/-- $Q(i) := \sum_{j<i}P_j$ of lemma `F28b.shadowX` (the number of 1s among the first $i$ letters of the word $P$).
The word is `P : ℕ → Bool`, and `P j = true` is $P_j = 1$ in the written proof. Values beyond the length $J$ are not used. -/
def Qw (P : ℕ → Bool) (i : ℕ) : ℕ := ((Finset.range i).filter (fun j => P j = true)).card

/-- $R_{a,b} := \{(y, x) \mid \exists m \in \mathbb N : \lvert y - a2^m\rvert \le b(x+1)\}$.
`b` is a real number. -/
def Rab (a : ℕ) (b : ℝ) (y x : ℕ) : Prop := ∃ m : ℕ, |(y : ℝ) - (a : ℝ) * 2 ^ m| ≤ b * ((x : ℝ) + 1)

/-- $R_{\Lambda,b} := \bigcup_{\lambda \in \Lambda}R_{\lambda,b}$ ($\Lambda$ a finite set of positive odd numbers). -/
def RLam (Λ : Finset ℕ) (b : ℝ) (y x : ℕ) : Prop := ∃ lam ∈ Λ, Rab lam b y x

/-! ## Lemma `F28b.shadowX` (proved in the written proof) -/

/-- **Lemma `F28b.shadowX`** (proved in the written proof). Statement in the written proof:
"Let $P = (P_0, \dots, P_{J-1}) \in \{0, 1\}^J$ and $Q(i) := \sum_{j<i}P_j$. There is $v \in [0, 2^J)$ with
$T^i(v) \equiv P_i \pmod 2$ for all $i < J$ (the Terras bijection; existence is part (c) of the proof). For an integer $h \ge 0$, $x := v + 2^Jh$ and
$0 \le i \le J$, $T^i(x) = 3^{Q(i)}2^{J-i}(h + \theta_i)$ with $\theta_i := T^i(v)/(3^{Q(i)}2^{J-i}) \in [0, 2)$."
Form used (equivalent): the first half is existence; the second half is "for **every** $v$ with that property" (the formula in the written proof holds for any choice of
$v$, and either reading in the written proof follows from this form). The formula for $\theta_i$ is written without division: $T^i(x) = 3^{Q(i)}2^{J-i}h + T^i(v)$ and
$0 \le T^i(v) < 2\cdot3^{Q(i)}2^{J-i}$ ($\theta_i \ge 0$ is automatic for natural numbers).
All assumptions: $J \ge 0$, the word is arbitrary. No order occurs. -/
def shadowX_stmt : Prop :=
  ∀ (J : ℕ) (P : ℕ → Bool),
    (∃ v, v < 2 ^ J ∧ ∀ i, i < J → T^[i] v % 2 = (if P i then 1 else 0)) ∧
    ∀ v, v < 2 ^ J → (∀ i, i < J → T^[i] v % 2 = (if P i then 1 else 0)) →
      ∀ (h i : ℕ), i ≤ J →
        T^[i] (v + 2 ^ J * h) = 3 ^ Qw P i * 2 ^ (J - i) * h + T^[i] v ∧
        T^[i] v < 2 * 3 ^ Qw P i * 2 ^ (J - i)

/-! ## Lemma `F28b.step` (proved in the written proof) -/

/-- $\kappa(q_*) := \frac12\min_{1 \le Q \le q_*+1}\lVert Q\vartheta\rVert$ of lemma `F28b.step`. -/
noncomputable def kappaStep (qs : ℕ) : ℝ :=
  (1 / 2) * (Finset.Icc 1 (qs + 1)).inf' (Finset.nonempty_Icc.mpr (by omega))
    (fun Q : ℕ => distZ ((Q : ℝ) * vartheta))

/-- **Lemma `F28b.step` (signed Dirichlet approximation)** (proved in the written proof). Statement in the written proof:
"For an integer $q_* \ge 1$ let $\kappa(q_*) := \frac12\min_{1 \le Q \le q_*+1}\lVert Q\vartheta\rVert$ (positive since $\vartheta$ is irrational).
Let $\beta \in \{-1, 0, 1\}$, $0 < \pi \le \kappa(q_*)$, $\sigma \in \{-1, 0, 1\}$. Then there are integers $q \ge q_*$ and $n$ such that
$\varepsilon := (q - \beta)\vartheta - n$ satisfies $0 < \lvert\varepsilon\rvert < \pi$, and if $\sigma \ne 0$ the sign of $\varepsilon$ is
$\sigma$."
Form used (equivalent): $q \ge q_* \ge 1$, so $q$ is a natural number (`q : ℕ`); $n$ is an integer. "The sign is $\sigma$" is $\sigma\varepsilon > 0$.
All assumptions: $q_* \ge 1$, $\beta, \sigma \in \{-1, 0, 1\}$, $0 < \pi \le \kappa(q_*)$. -/
def step_stmt : Prop :=
  ∀ (qs : ℕ), 1 ≤ qs → ∀ (β : ℤ), (β = -1 ∨ β = 0 ∨ β = 1) →
  ∀ (π : ℝ), 0 < π → π ≤ kappaStep qs →
  ∀ (σ : ℤ), (σ = -1 ∨ σ = 0 ∨ σ = 1) →
    ∃ (q : ℕ) (n : ℤ), qs ≤ q ∧
      0 < |((q : ℝ) - β) * vartheta - n| ∧ |((q : ℝ) - β) * vartheta - n| < π ∧
      (σ ≠ 0 → 0 < (σ : ℝ) * (((q : ℝ) - β) * vartheta - n))

/-! ## Theorem `F28b.altChain` (proved in the written proof) -/

/-- **Theorem `F28b.altChain`** (proved in the written proof). Statement in the written proof:
"Let $D \ge 8$ be an integer, $b > 0$ a real number, $t \ge 1$ an integer. Let $e := \lfloor\log_2D\rfloor$, $\alpha := \log_2D - e \in [0, 1)$
($2^{e+2}/3$ is not an integer, so $\alpha \ne c_2$). Define the class sequence $(a_k)_{1 \le k \le t}$ by (I) if $\alpha < c_2$ (including $\alpha = 0$),
$a_k := 1$ ($k$ odd), $a_k := 3$ ($k$ even); (II) if $\alpha > c_2$ or $\alpha = 0$, $a_k := 1$ (all $k$)
(for $\alpha = 0$ either may be taken). Then for infinitely many $x \in \mathbb N$ the first long points $y_1(x), \dots, y_t(x)$ are
defined, and for each $k \le t$ there is $m_k \in \mathbb N$ with $\lvert y_k(x) - a_k2^{m_k}\rvert \le \tfrac{b}{2}(x+1)$."
Form used (equivalent): $\alpha = \log_2D - \lfloor\log_2D\rfloor$ is `Int.fract (Real.logb 2 D)`. The class sequence is a function `a`, assumed to have
form (I) or form (II) (values for $k > t$ or $k = 0$ are not used). "Infinitely many $x$" is "for every $N$ there is
$x \ge N$". "$y_1, \dots, y_t$ are defined" is `TransCh.IsChain D x t y` (`y` is unique on $0..t$).
The "in particular" part is `altChainR_stmt`. All assumptions: $D \ge 8$ (natural number), $b > 0$ (real), $t \ge 1$. No order occurs. -/
def altChain_stmt : Prop :=
  ∀ (D : ℕ), 8 ≤ D → ∀ (b : ℝ), 0 < b → ∀ (t : ℕ), 1 ≤ t →
  ∀ (a : ℕ → ℕ),
    ((Int.fract (Real.logb 2 (D : ℝ)) < c2 ∧ ∀ k, a k = if k % 2 = 1 then 1 else 3) ∨
      ((c2 < Int.fract (Real.logb 2 (D : ℝ)) ∨ Int.fract (Real.logb 2 (D : ℝ)) = 0) ∧ ∀ k, a k = 1)) →
    ∀ N : ℕ, ∃ x, N ≤ x ∧ ∃ y : ℕ → ℕ, TransCh.IsChain D x t y ∧
      ∀ k, 1 ≤ k → k ≤ t → ∃ m : ℕ, |(y k : ℝ) - (a k : ℝ) * 2 ^ m| ≤ b / 2 * ((x : ℝ) + 1)

/-- The "in particular, $(y_k(x), x) \in R_{a_k,b} \subseteq R_{1,b} \cup R_{3,b}$ ($1 \le k \le t$)" of theorem `F28b.altChain`
(the last sentence of the statement in the written proof; the assumptions are those of `altChain_stmt`). -/
def altChainR_stmt : Prop :=
  ∀ (D : ℕ), 8 ≤ D → ∀ (b : ℝ), 0 < b → ∀ (t : ℕ), 1 ≤ t →
  ∀ (a : ℕ → ℕ),
    ((Int.fract (Real.logb 2 (D : ℝ)) < c2 ∧ ∀ k, a k = if k % 2 = 1 then 1 else 3) ∨
      ((c2 < Int.fract (Real.logb 2 (D : ℝ)) ∨ Int.fract (Real.logb 2 (D : ℝ)) = 0) ∧ ∀ k, a k = 1)) →
    ∀ N : ℕ, ∃ x, N ≤ x ∧ ∃ y : ℕ → ℕ, TransCh.IsChain D x t y ∧
      ∀ k, 1 ≤ k → k ≤ t → Rab (a k) b (y k) x ∧ (Rab 1 b (y k) x ∨ Rab 3 b (y k) x)

/-! ## Lemma `F28b.dense` and corollary `F28b.altChainL` (proved in the written proof) -/

/-- **Lemma `F28b.dense` (one-sided inhomogeneous approximation)** (proved in the written proof). Statement in the written proof:
"For real $\xi$, an integer $q_* \ge 1$, $0 < \pi < 1/2$ and $\sigma \in \{-1, +1\}$, there are integers $q \ge q_*$ and $n$ with
$\sigma(q\vartheta - \xi - n) \in (0, \pi)$."
Form used (equivalent): $q \ge q_* \ge 1$, so `q : ℕ`. All assumptions are as in the written proof. -/
def dense_stmt : Prop :=
  ∀ (ξ : ℝ) (qs : ℕ), 1 ≤ qs → ∀ (π : ℝ), 0 < π → π < 1 / 2 → ∀ (σ : ℤ), (σ = -1 ∨ σ = 1) →
    ∃ (q : ℕ) (n : ℤ), qs ≤ q ∧
      0 < (σ : ℝ) * ((q : ℝ) * vartheta - ξ - n) ∧ (σ : ℝ) * ((q : ℝ) * vartheta - ξ - n) < π

/-- The window condition of corollary `F28b.altChainL`, and the edge $\lambda \to \lambda'$ of the class graph $\bar\Gamma_D(\Lambda)$:
there is an integer $\ell$ with $\log_2D \le \log_2(\lambda'/\lambda) + \ell \le \log_2(1.5D)$ (closed window; equality at the ends is allowed;
$\lambda = \lambda'$ is allowed). $1.5D$ is `(3 / 2) * D`. Only the case $\lambda, \lambda' > 0$ is used. -/
def WinEdge (D lam lam' : ℕ) : Prop :=
  ∃ ℓ : ℤ, Real.logb 2 (D : ℝ) ≤ Real.logb 2 ((lam' : ℝ) / (lam : ℝ)) + ℓ ∧
    Real.logb 2 ((lam' : ℝ) / (lam : ℝ)) + ℓ ≤ Real.logb 2 ((3 / 2 : ℝ) * (D : ℝ))

/-- **Corollary `F28b.altChainL`** (proved in the written proof). Statement in the written proof:
"Let $D \ge 8$ be an integer, $b > 0$, $t \ge 1$, and $\lambda_1, \dots, \lambda_t$ positive odd numbers such that for each $1 \le k < t$ there is an integer
$\ell_k$ with $\log_2D \le \log_2(\lambda_{k+1}/\lambda_k) + \ell_k \le \log_2(1.5D)$ (closed window; equality at the ends allowed). Then for infinitely
many $x$, $y_1(x), \dots, y_t(x)$ are defined and $\lvert y_k(x) - \lambda_k2^{m_k}\rvert \le \frac b2(x+1)$
($m_k \in \mathbb N$, $1 \le k \le t$)."
Form used (equivalent): the class sequence is a function `lam` (only the values for $1 \le k \le t$ are used). "Positive odd" is `lam k % 2 = 1` (odd, hence
positive). The window condition is `WinEdge`. "Infinitely many $x$" and "defined" are written as in `altChain_stmt`.
All assumptions: $D \ge 8$, $b > 0$, $t \ge 1$, each $\lambda_k$ positive odd, consecutive classes satisfy the window condition. No order occurs. -/
def altChainL_stmt : Prop :=
  ∀ (D : ℕ), 8 ≤ D → ∀ (b : ℝ), 0 < b → ∀ (t : ℕ), 1 ≤ t →
  ∀ (lam : ℕ → ℕ), (∀ k, 1 ≤ k → k ≤ t → lam k % 2 = 1) →
    (∀ k, 1 ≤ k → k < t → WinEdge D (lam k) (lam (k + 1))) →
    ∀ N : ℕ, ∃ x, N ≤ x ∧ ∃ y : ℕ → ℕ, TransCh.IsChain D x t y ∧
      ∀ k, 1 ≤ k → k ≤ t → ∃ m : ℕ, |(y k : ℝ) - (lam k : ℝ) * 2 ^ m| ≤ b / 2 * ((x : ℝ) + 1)

/-! ## Run-boundedness, the number of transitions, lemma `F28b.runCount`, theorem `F28b.rbBar` (proved in the written proof) -/

/-- The definition "$F \subseteq \mathbb N^2$ is $(r, k_0)$-run-bounded ($r \ge 1$, $k_0 \ge 1$)": for all $x$ and $k \ge k_0$,
if $y_k(x), \dots, y_{k+r}(x)$ are defined, then $(y_k, x), \dots, (y_{k+r}, x)$ do not all lie in $F$. The chain
is the sequence of first long points of $D$ (`TransCh.IsChain`), so $D$ is an argument. $r \ge 1$, $k_0 \ge 1$ are part of the definition (as in the written proof). -/
def RunBounded (D r k0 : ℕ) (F : ℕ → ℕ → Prop) : Prop :=
  1 ≤ r ∧ 1 ≤ k0 ∧ ∀ (x k : ℕ) (y : ℕ → ℕ), k0 ≤ k → TransCh.IsChain D x (k + r) y →
    ¬ ∀ j, k ≤ j → j ≤ k + r → F (y j) x

open Classical in
/-- The number of transitions $\tau_t(x) := \#\{k \in [1, t-1] \mid \exists i \ne j : (y_k(x), x) \in F_i,\
(y_{k+1}(x), x) \in F_j\}$ of theorem `F28a.transChM_stmt`. The chain `y` is an argument (under `TransCh.IsChain D x t y` the values of `y` on $0..t$ are unique).
The `Decidable` instances come from classical logic (the meaning of the count does not change). -/
noncomputable def transCount {ι : Type} (F : ι → ℕ → ℕ → Prop) (x t : ℕ) (y : ℕ → ℕ) : ℕ :=
  ((Finset.Icc 1 (t - 1)).filter (fun k => ∃ i j, i ≠ j ∧ F i (y k) x ∧ F j (y (k + 1)) x)).card

/-- The hypothesis "sparse transitions" of theorem `F28a.transChM_stmt`: for some $\psi$ ($\psi(t)/t \to 0$), for all $x$ and
all $t$ for which $y_1, \dots, y_t$ are defined, $\tau_t(x) \le \psi(t)$.
Difference from the written proof (an equivalent rewriting): the count condition is restricted to $t \ge 1$. At $t = 0$, $\tau = 0$, and the written proof's form only requires
$\psi(0) \ge 0$ there. Replacing $\psi(0)$ by $\max(\psi(0), 0)$ in a $\psi$ satisfying this form gives the written proof's form (the limit does not depend on the value
at 0), and the converse is trivial, so "transitions are sparse for some $\psi$" is equivalent to the written proof. Hence the hypotheses of `F28b.rbBar` and `Absorbable` have
the same strength as in the written proof. $\psi \ge 0$ is not required (nor is it in the written proof). -/
def TransSparse {ι : Type} (D : ℕ) (ψ : ℕ → ℝ) (F : ι → ℕ → ℕ → Prop) : Prop :=
  Filter.Tendsto (fun t : ℕ => ψ t / (t : ℝ)) Filter.atTop (nhds 0) ∧
    ∀ (x t : ℕ) (y : ℕ → ℕ), 1 ≤ t → TransCh.IsChain D x t y → (transCount F x t y : ℝ) ≤ ψ t

/-- $r^* := \max_jr_j$ of lemma `F28b.runCount` (1 if $p = 0$). Run-boundedness includes $r_j \ge 1$, so for $p \ge 1$
`max 1 (sup r)` equals $\max_jr_j$. -/
def rStar {ι : Type} [Fintype ι] (r : ι → ℕ) : ℕ := max 1 (Finset.univ.sup r)

/-- The remark after the definition: "if $S$ is self-avoiding, then $S \times \mathbb N$ is $(1, 1)$-run-bounded" (proved; a one-line remark in the written proof).
All assumptions: $D$ any natural number, $S$ self-avoiding (for $D$). -/
def selfAvoidRB_stmt : Prop :=
  ∀ (D : ℕ) (S : ℕ → Prop), TransCh.SelfAvoid D S → RunBounded D 1 1 (fun y _ => S y)

/-- **Lemma `F28b.runCount`** (proved in the written proof). Statement in the written proof:
"Let $H_1, \dots, H_s$ be $D$-chain-sparse with rates $\varphi_i$, $F_1, \dots, F_p$ $(r_j, k_j)$-run-bounded, and $\tau_t(x)$ as in theorem `F28a.transChM_stmt`
(the number of transitions between the $F_i$). Let $\Phi := \sum_i\varphi_i$, $r^* := \max_jr_j$, $k^* := \max_jk_j$ ($r^* = 1$,
$k^* = 1$ if $p = 0$). If for $x$ and $t$ the points $y_1, \dots, y_t$ are defined and every $(y_k, x)$ ($1 \le k \le t$) lies in
$H_1 \cup \cdots \cup H_s \cup F_1 \cup \cdots \cup F_p$, then $t \le \Phi(t) + k^* + r^*(\Phi(t) + \tau_t(x) + 1)$."
Form used (equivalent): $s, p \ge 0$ are written as finite index types `ιH`, `ιF` (empty allowed). $k^*$ is `rStar k0` (the same `max 1 sup`).
$D$ is any natural number (the counting in the written proof does not use the size of $D$), $t \ge 0$ ($t = 0$ is trivial).
All assumptions: as in the statement above. No order occurs. -/
def runCount_stmt : Prop :=
  ∀ (D : ℕ) {ιH ιF : Type} [Fintype ιH] [Fintype ιF]
    (H : ιH → ℕ → ℕ → Prop) (φ : ιH → ℕ → ℝ), (∀ i, TransCh.ChainSparse D (φ i) (H i)) →
  ∀ (F : ιF → ℕ → ℕ → Prop) (r k0 : ιF → ℕ), (∀ j, RunBounded D (r j) (k0 j) (F j)) →
  ∀ (x t : ℕ) (y : ℕ → ℕ), TransCh.IsChain D x t y →
    (∀ k, 1 ≤ k → k ≤ t → (∃ i, H i (y k) x) ∨ (∃ j, F j (y k) x)) →
    (t : ℝ) ≤ (∑ i, φ i t) + (rStar k0 : ℝ) +
      (rStar r : ℝ) * ((∑ i, φ i t) + (transCount F x t y : ℝ) + 1)

/-- **Theorem `F28b.rbBar`** (proved in the written proof). Statement in the written proof:
"In theorem `F28a.transChM_stmt`, replace '$S_i$ is self-avoiding and $F_i \subseteq S_i \times \mathbb N$' by '$F_i$ is $(r_i, k_i)$-run-bounded'
(still assuming sparse transitions $\tau_t(x) \le \psi(t)$); then there is no cover." Theorem `F28a.transChM_stmt` is theorem `TransCh.transCh` with
$F_{\mathrm{sa}}$ replaced by $F_1 \cup \cdots \cup F_p$. Expanded statement: "Let $\prec$ be transitive and well-founded with
$T(n) \prec n$ for all $n > 2$. Then for no $D \ge 8$ is $\prec \cap F_D \subseteq \bigcup_lG_l \cup \bigcup_iH_i \cup \bigcup_jF_j \cup (\mathbb N \times X_0)$
($G_l$ good, $H_i$ chain-sparse, $F_j$ run-bounded with sparse transitions, $X_0$ finite; none of them is assumed to be contained in
$\prec$)."
All assumptions: `≺` is transitive, well-founded and descends at every step (`Y2U.Barrier`, no waiting); automaticity is not assumed. $D \ge 8$. The index types
are finite (possibly empty). No base quantity occurs. -/
def rbBar_stmt : Prop :=
  ∀ {R : ℕ → ℕ → Prop}, Y2U.Barrier R →
  ∀ D : ℕ, 8 ≤ D →
  ∀ {ιG ιH ιF : Type} [Fintype ιG] [Fintype ιH] [Fintype ιF]
    (G : ιG → ℕ → ℕ → Prop) (E K : ιG → ℕ), (∀ l, TransCh.Good R (E l) (K l) (G l)) →
  ∀ (H : ιH → ℕ → ℕ → Prop) (φ : ιH → ℕ → ℝ), (∀ i, TransCh.ChainSparse D (φ i) (H i)) →
  ∀ (F : ιF → ℕ → ℕ → Prop) (r k0 : ιF → ℕ), (∀ j, RunBounded D (r j) (k0 j) (F j)) →
  ∀ (ψ : ℕ → ℝ), TransSparse D ψ F →
  ∀ X0 : Finset ℕ,
    ¬ ∀ y x, R y x → TransCh.FD D y x →
        (∃ l, G l y x) ∨ (∃ i, H i y x) ∨ (∃ j, F j y x) ∨ x ∈ X0

/-- The second half of theorem `F28b.rbBar`: "if $p = 1$ there are no transitions ($\tau = 0$), and the transition hypothesis is not needed".
The assumptions are those of `rbBar_stmt` without the transition sparsity and with a single run-bounded cell. -/
def rbBarOne_stmt : Prop :=
  ∀ {R : ℕ → ℕ → Prop}, Y2U.Barrier R →
  ∀ D : ℕ, 8 ≤ D →
  ∀ {ιG ιH : Type} [Fintype ιG] [Fintype ιH]
    (G : ιG → ℕ → ℕ → Prop) (E K : ιG → ℕ), (∀ l, TransCh.Good R (E l) (K l) (G l)) →
  ∀ (H : ιH → ℕ → ℕ → Prop) (φ : ιH → ℕ → ℝ), (∀ i, TransCh.ChainSparse D (φ i) (H i)) →
  ∀ (F : ℕ → ℕ → Prop) (r k0 : ℕ), RunBounded D r k0 F →
  ∀ X0 : Finset ℕ,
    ¬ ∀ y x, R y x → TransCh.FD D y x →
        (∃ l, G l y x) ∨ (∃ i, H i y x) ∨ F y x ∨ x ∈ X0

/-! ## The class graph, theorem `F28b.dicho*`, corollary `F28b.noAbsorb` (proved in the written proof) -/

/-- "$\bar\Gamma_D(\Lambda)$ has a directed cycle (self-loops included)": there is a closed walk of length $n \ge 1$,
$w_0 \to w_1 \to \cdots \to w_n = w_0$ (vertices in $\Lambda$, edges `WinEdge`). $n = 1$ is a self-loop.
It is written with walks that may repeat vertices, but a closed walk contains a simple cycle (take a shortest one), so this is equivalent. -/
def HasCycle (D : ℕ) (Λ : Finset ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ w : ℕ → ℕ, (∀ i, i ≤ n → w i ∈ Λ) ∧
    (∀ i, i < n → WinEdge D (w i) (w (i + 1))) ∧ w n = w 0

/-- **Theorem `F28b.dicho*` (a), first half** (proved in the written proof). Statement in the written proof:
"Let $\Lambda$ be a finite set of positive odd numbers, $D \ge 8$ an integer, $b > 0$. If $\bar\Gamma_D(\Lambda)$ has no directed cycle (self-loops included),
then $R_{\Lambda,b}$ is $(\lvert\Lambda\rvert, k_0)$-run-bounded, with $k_0$ depending only on $(\Lambda, D, b)$."
Form used: "$k_0$ depends only on $(\Lambda, D, b)$" is the quantifier order ($\exists k_0$ after $\Lambda, D, b$). The run length is
`max 1 Λ.card`: for $\Lambda \ne \emptyset$ it is $\lvert\Lambda\rvert$ itself (as in the written proof). For $\Lambda = \emptyset$ the written proof's
$(0, k_0)$-run-boundedness is outside the definition (which needs $r \ge 1$), and here $(1, k_0)$ is stated (trivial, since $R_\emptyset$ is empty).
All assumptions: $\Lambda$ a finite set of positive odd numbers (`% 2 = 1`), $D \ge 8$, $b > 0$, no cycle. No order occurs. -/
def dichoA_stmt : Prop :=
  ∀ (Λ : Finset ℕ), (∀ lam ∈ Λ, lam % 2 = 1) → ∀ D : ℕ, 8 ≤ D → ∀ b : ℝ, 0 < b →
    ¬ HasCycle D Λ → ∃ k0 : ℕ, RunBounded D (max 1 Λ.card) k0 (RLam Λ b)

/-- **Theorem `F28b.dicho*` (a), second half**. Statement in the written proof: "Hence by theorem `F28b.rbBar` ($p = 1$, $F_1 := R_{\Lambda,b}$),
$R_{\Lambda,b}$ can be added to a barrier together with good relations, chain-sparse cells and a finite set."
All assumptions: `≺` is transitive, well-founded and descends at every step (`Y2U.Barrier`); $\Lambda$ is a finite set of positive odd numbers with no cycle in
$\bar\Gamma_D(\Lambda)$; $D \ge 8$; $b > 0$; finitely many (possibly no) good relations and chain-sparse cells; $X_0$ finite. -/
def dichoABar_stmt : Prop :=
  ∀ {R : ℕ → ℕ → Prop}, Y2U.Barrier R →
  ∀ (Λ : Finset ℕ), (∀ lam ∈ Λ, lam % 2 = 1) → ∀ D : ℕ, 8 ≤ D → ∀ b : ℝ, 0 < b →
    ¬ HasCycle D Λ →
  ∀ {ιG ιH : Type} [Fintype ιG] [Fintype ιH]
    (G : ιG → ℕ → ℕ → Prop) (E K : ιG → ℕ), (∀ l, TransCh.Good R (E l) (K l) (G l)) →
  ∀ (H : ιH → ℕ → ℕ → Prop) (φ : ιH → ℕ → ℝ), (∀ i, TransCh.ChainSparse D (φ i) (H i)) →
  ∀ X0 : Finset ℕ,
    ¬ ∀ y x, R y x → TransCh.FD D y x →
        (∃ l, G l y x) ∨ (∃ i, H i y x) ∨ RLam Λ b y x ∨ x ∈ X0

/-- **Theorem `F28b.dicho*` (b)** (proved in the written proof). Statement in the written proof:
"If $\bar\Gamma_D(\Lambda)$ has a directed cycle, then for every $t$ and infinitely many $x$, $(y_k(x), x) \in R_{\Lambda,b}$
($1 \le k \le t$). In particular $R_{\Lambda,b} \cap F_D$ is not $D$-chain-sparse and is not run-bounded for any $(r, k_0)$."
Form used (equivalent): three conjuncts. "Not $D$-chain-sparse" means that `ChainSparse` fails for every rate $\varphi$.
All assumptions: $\Lambda$ a finite set of positive odd numbers, $D \ge 8$, $b > 0$, a cycle exists. No order occurs. -/
def dichoB_stmt : Prop :=
  ∀ (Λ : Finset ℕ), (∀ lam ∈ Λ, lam % 2 = 1) → ∀ D : ℕ, 8 ≤ D → ∀ b : ℝ, 0 < b →
    HasCycle D Λ →
      (∀ t N : ℕ, ∃ x, N ≤ x ∧ ∃ y : ℕ → ℕ, TransCh.IsChain D x t y ∧
        ∀ k, 1 ≤ k → k ≤ t → RLam Λ b (y k) x) ∧
      (∀ φ : ℕ → ℝ, ¬ TransCh.ChainSparse D φ (fun y x => RLam Λ b y x ∧ TransCh.FD D y x)) ∧
      (∀ r k0 : ℕ, ¬ RunBounded D r k0 (fun y x => RLam Λ b y x ∧ TransCh.FD D y x))

/-- "Absorbable by this method", in the form of the statement of corollary `F28b.noAbsorb` (restricted to this form rather than a general definition of the method):
for a relation $P$, $P \cap F_D$ is contained in the union of finitely many $D$-chain-sparse cells, finitely many run-bounded cells with sparse transitions
(including self-avoiding cells: `selfAvoidRB_stmt`) and $\mathbb N \times X_0$ ($X_0$ finite).
Good relations (which use $\prec$) are not included in this form (nor are they in corollary `F28b.noAbsorb` in the written proof). -/
def Absorbable (D : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∃ (ιH ιF : Type) (_ : Fintype ιH) (_ : Fintype ιF) (H : ιH → ℕ → ℕ → Prop) (φ : ιH → ℕ → ℝ)
    (F : ιF → ℕ → ℕ → Prop) (r k0 : ιF → ℕ) (ψ : ℕ → ℝ) (X0 : Finset ℕ),
    (∀ i, TransCh.ChainSparse D (φ i) (H i)) ∧ (∀ j, RunBounded D (r j) (k0 j) (F j)) ∧
    TransSparse D ψ F ∧
    ∀ y x, P y x → TransCh.FD D y x → (∃ i, H i y x) ∨ (∃ j, F j y x) ∨ x ∈ X0

/-- **Corollary `F28b.noAbsorb`** (proved in the written proof). Statement in the written proof: "For a positive odd $\lambda$
and $\Lambda \supseteq \{\lambda, 3\lambda\}$, and for every integer $D \ge 8$ and $b > 0$, $R_{\Lambda,b} \cap F_D$ is not contained in the union of finitely
many $D$-chain-sparse cells, finitely many run-bounded cells with sparse transitions (including self-avoiding cells) and $\mathbb N \times X_0$ ($X_0$ finite)."

Form used (equivalent): "not contained" is `¬ Absorbable D (RLam Λ b)`. $\Lambda$ is a finite set of positive odd numbers (the definition of $R_{\Lambda,b}$ on
paper). All assumptions: $\lambda$ positive odd, $\Lambda$ a finite set of positive odd numbers with $\lambda, 3\lambda \in \Lambda$, $D \ge 8$, $b > 0$.
No order occurs. The "in particular" part is `noAbsorb13_stmt`. -/
def noAbsorb_stmt : Prop :=
  ∀ (lam : ℕ), lam % 2 = 1 → ∀ (Λ : Finset ℕ), (∀ l ∈ Λ, l % 2 = 1) → lam ∈ Λ → 3 * lam ∈ Λ →
  ∀ D : ℕ, 8 ≤ D → ∀ b : ℝ, 0 < b → ¬ Absorbable D (RLam Λ b)

/-- The "in particular, the two-class cell $R_{1,b} \cup R_{3,b}$ cannot be absorbed for any $D$" of corollary `F28b.noAbsorb`. -/
def noAbsorb13_stmt : Prop :=
  ∀ D : ℕ, 8 ≤ D → ∀ b : ℝ, 0 < b → ¬ Absorbable D (fun y x => Rab 1 b y x ∨ Rab 3 b y x)

/-- **The dichotomy of the remark** (status in the written proof: $\Rightarrow$ is proved by (a); the contrapositive of $\Leftarrow$ is a proof sketch,
"by the same counting as in the proof of corollary `F28b.noAbsorb`, not written out separately"; in words: "absorbable by this method exactly when
the class graph is acyclic"). Statement in the written proof: "for some $D \ge 8$, $\bar\Gamma_D(\Lambda)$ is acyclic $\iff$ absorbable at that $D$."
"Absorbable" is in the form `Absorbable`. All assumptions: $\Lambda$ a finite set of positive odd numbers, $D \ge 8$, $b > 0$. -/
def dichoIff_stmt : Prop :=
  ∀ (Λ : Finset ℕ), (∀ lam ∈ Λ, lam % 2 = 1) → ∀ D : ℕ, 8 ≤ D → ∀ b : ℝ, 0 < b →
    (Absorbable D (RLam Λ b) ↔ ¬ HasCycle D Λ)

/-- The claim (answer to the question of type (i)) "sparse transitions between $R_{1,b}$ and $R_{3,b}$ fail unconditionally (by theorem `F28b.altChain`,
$\tau_t(x) = t - 1$)" (proved in the written proof, as a consequence of theorem `F28b.altChain`; the conclusion does not depend on self-avoidance). In the written proof it is
written for $\alpha \in (0, c_2)$. Here it is stated on the range $\alpha < c_2$ of case (I) of theorem `F28b.altChain` (including $\alpha = 0$; the wider range). For
$\alpha > c_2$ the chain is the class-1-only chain of (II), and this conclusion is not stated (neither truth nor falsity is claimed. Heuristic: building with
`F28b.altChainL` a three-point pattern $1 \to 3 \to \lambda \to 1$ (with a class $\lambda$ outside $R_{1,b} \cup R_{3,b}$ in between) gives $\tau_t \approx t/3$, so
sparse transitions are expected to fail also for $\alpha \in (c_2, c_1]$; a preliminary survey of where the edges lie ($D < 200$) is numerical).
All assumptions: $D \ge 8$, $\{\log_2D\} < c_2$, $b > 0$. -/
def transNot13_stmt : Prop :=
  ∀ D : ℕ, 8 ≤ D → Int.fract (Real.logb 2 (D : ℝ)) < c2 → ∀ b : ℝ, 0 < b →
    (∀ t : ℕ, 1 ≤ t → ∃ x, ∃ y : ℕ → ℕ, TransCh.IsChain D x t y ∧
      transCount ![Rab 1 b, Rab 3 b] x t y = t - 1) ∧
    ∀ ψ : ℕ → ℝ, ¬ TransSparse D ψ ![Rab 1 b, Rab 3 b]

end Collatz.Buchi.R3.F28b
