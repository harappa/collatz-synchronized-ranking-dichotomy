import CollatzProof.Buchi.R3.TransCh.Statements
import CollatzProof.Buchi.R3.ChainDio.Statements
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Statements of `R3/F28a` (additive cells over `TransCh.transCh`)

Source: the written proof (`F28a.gAut_stmt`, `F28a.gPow_stmt`, `F28a.rich_stmt`, `U_K3`, `U_K2`; `U_GAMMA`;
the cells $\mathcal C''_{\mathrm{tol}}$, $\mathcal C'_{\mathrm{tol}}$, $\mathcal C^+$, $\mathcal C^\natural$, $\mathcal C^\flat$;
`U_WIDTH3`; the remark after the definition of chain-sparse, `F28a.chainDio_stmt`, `F28a.transChEx_stmt`; `F28a.chainDioInh_stmt`;
`F28a.chain3T_stmt`, `F28a.chain3TEx_stmt`; `F28a.chain23_stmt`; `F28a.win_stmt`, `F28a.saPow_stmt`, `F28a.transChSA_stmt`; `F28a.transChM_stmt`, `U_TRSHORT`;
the family corollary of `F28a.saPow_stmt`; `F28a.chain4T_stmt`, `F28a.chain4TEx_stmt`).

No proofs are written here (only the statements and the definitions they need).

**Adjustments made in the statements**: (1) $\#\mathcal K \le 1 + \max(0, g)$, and the positive parts of $g$ and $K_\Delta$ in the rates (`chainDioInh_stmt`, `phi3o`,
`phi23o`, `phi4o`). (2) $\eta_\beta$ is an infimum, not a minimum (`etaBetaO`). (3) The class condition on (P3) of the written proof is not put into the statements (it is not used for the
additive cells of `R3/F28a`). In addition, $D \ge \max(8, 2b)$ in the relaxed form of the corollary `F28a.chain3TEx_stmt`, and $n \ge 1$ in $\mathcal C^\flat$.
Corrections concerning an example that is not formalized have no effect here
(that example is replaced by item 5 of `F28a.transChEx_stmt`).

Notation: `R y x` means `y ≺ x`. `T` is `Collatz.Buchi.T` (`T 0 = 0`). The base definitions `TransCh.FD`, `IsChain`, `Good`, `ChainSparse`,
`SelfAvoid`, `MatveevCor23Hyp`, `kappa0`, as well as `Y2U.FirstLong`, `Y2U.Exc`, `Y2U.Barrier` of `Y2U` and
`ChainDio.Delta`, `ChainDio.CondDIOp`, `CondP3p`, `CondP23p` of `ChainDio`, are used as they are (not redefined).
$D$ is a natural number (`D : ℕ`; the source does not state the type of $D$, but `F28a.win_stmt`, `F28a.saPow_stmt` and `U_TRSHORT` use "$D$ is an integer").
The names `gO`, `phi3o`, `phi23o`, `etaBetaO` were chosen to avoid clashing with the mirror images in `ChainDio` (`gP`, `phi3T`, `phi23`, `etaBeta`)
(`o` stands for the original orientation).
**Dependence of non-vacuity**: the statements of the form `MatveevCor23Hyp →` rely on the transcription following from the original text.
**Vacuity of the barrier hypothesis**: the existence of `R` satisfying `Y2U.Barrier R` (transitive, well-founded, every step) for $T$ is
equivalent to every orbit with $n > 2$ reaching $\{0, 1, 2\}$ (the Collatz conjecture). This is a written argument; of its two directions only the first is checked in Lean (that such an `R` gives `F34.CollatzConj` is `F34.l4_conj_of_desc`, which does not need transitivity): well-foundedness and every-step descent make the descending sequence of an orbit finite; conversely, under the
conjecture, "comes later in the orbit, passing only through values greater than 2" is a barrier. So whether the barrier claims are vacuous depends on the conjecture; this is due to the type of the claims
(barriers to a method). The same applies to the well-foundedness and every-step hypotheses of `gPow_stmt`.
**Number of statements, and proved results that are not statements**: there are 32 `def …_stmt`. The results proved in the source but not stated here are
three items (i), (ii), (iii) ((i) overlaps with `F28a.gPow_stmt`), the chain lemma of module `U_ChainB` of `R3/TransCh` (a component of the proof of `TransCh.transCh`), a richness lemma and a covering corollary of the written proof
(of the type where cells enter $\prec$, outside `TransCh.transCh`), and the class condition on (P3) (left out on purpose, see (3) above). None of them is needed for the corollaries on additive cells,
so they are not added to the statements.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

/-! ## Distance between powers of 2 and powers of 3 -/

/-- $\delta(m) := \min_{n \in \mathbb N}\lvert 2^m - 3^n\rvert$ (the infimum of a set of natural numbers, which is a minimum since the set is nonempty). -/
noncomputable def delta2 (m : ℕ) : ℕ :=
  sInf (Set.range fun n : ℕ => Int.natAbs ((2 : ℤ) ^ m - 3 ^ n))

/-- $\Gamma_0(x) := \max(\{1\} \cup \{2^m/\delta(m) + 1 \mid m \ge 1,\ \delta(m) \le x\})$.
Written as the supremum of a set of reals. Until the set is shown to be finite (lemma `F28a.gammaB_stmt`), the supremum need not equal a maximum
(if the set is infinite and not bounded above, Lean's `sSup` is 0). The statements `gammaB_stmt` and `gammaC_stmt` include this finiteness. -/
noncomputable def Gamma0 (x : ℕ) : ℝ :=
  sSup ({1} ∪ {r : ℝ | ∃ m : ℕ, 1 ≤ m ∧ delta2 m ≤ x ∧ r = (2 : ℝ) ^ m / (delta2 m : ℝ) + 1})

/-- **Lemma `F28a.gammaA_stmt`** (proved). Statement in the written proof:
"Let $\kappa_0 := 7.4732\times10^8\cdot\ln2\cdot\ln3$. Then $2^m/\delta(m) < 3(em)^{\kappa_0}$ for every $m \ge 1$."
$\kappa_0$ is the base definition `kappa0` ($C_1(2, 1)\ln2\ln3$; the value $C_1(2,1) = 7.4732\times10^8$ does not enter the statement).
All hypotheses: $m \ge 1$, and Corollary 2.3 of Matveev (2000) ($n = 2$, $(\alpha_1, \alpha_2) = (2, 3)$, $B = m$). -/
def gammaA_stmt : Prop :=
  MatveevCor23Hyp →
    ∀ m : ℕ, 1 ≤ m → (2 : ℝ) ^ m / (delta2 m : ℝ) < 3 * (Real.exp 1 * m) ^ kappa0

/-- **Lemma `F28a.gammaB_stmt`**. Statement in the written proof: "$\Gamma_0(x)$ is finite and nondecreasing in $x$, and
$\log\Gamma_0(x) = O(\log\log(x+3))$. In particular, $\log\Gamma_0(X)/\log X \to 0$."
"Finite" is written as "$\{m \ge 1 \mid \delta(m) \le x\}$ is finite" ($\Gamma_0$ is the maximum over it). $O$ is written as "there is a constant $C$ such that
for all $x$" (since $\log\log(x+3) \ge \log\log3 > 0$, this is equivalent to the form for sufficiently large $x$).
All hypotheses: Corollary 2.3 of Matveev (2000) (through `F28a.gammaA_stmt`). -/
def gammaB_stmt : Prop :=
  MatveevCor23Hyp →
    (∀ x : ℕ, Set.Finite {m : ℕ | 1 ≤ m ∧ delta2 m ≤ x}) ∧ Monotone Gamma0 ∧
    (∃ C : ℝ, ∀ x : ℕ, Real.log (Gamma0 x) ≤ C * Real.log (Real.log ((x : ℝ) + 3))) ∧
    Filter.Tendsto (fun X : ℕ => Real.log (Gamma0 X) / Real.log X) Filter.atTop (nhds 0)

/-- **Lemma `F28a.gammaC_stmt`**. Statement in the written proof: "If $m \ge 1$ and $\delta(m) \le x$, then $2^m + x \le \Gamma_0(x)(x+1)$."
All hypotheses: as stated, and Corollary 2.3 of Matveev (2000) (for $\Gamma_0$ being a maximum, through `F28a.gammaB_stmt`). -/
def gammaC_stmt : Prop :=
  MatveevCor23Hyp →
    ∀ m x : ℕ, 1 ≤ m → delta2 m ≤ x → (2 : ℝ) ^ m + x ≤ Gamma0 x * (x + 1)

/-! ## The lemma of module `U_WIDTH3` -/

/-- $m_\dagger$: the least integer such that "$m \ge m_\dagger$ implies $\kappa_0\log_2(em) \le m/2$"
(the infimum of a set of natural numbers; the set is nonempty since $\log_2(em) = o(m)$). -/
noncomputable def mDagger : ℕ :=
  sInf {M : ℕ | ∀ m : ℕ, M ≤ m → kappa0 * Real.logb 2 (Real.exp 1 * m) ≤ (m : ℝ) / 2}

/-- $W_a(x) := \log_2(3a) + \kappa_0\log_2\bigl(e\max(m_\dagger, 2\log_2(3x))\bigr)$. -/
noncomputable def Wa (a x : ℕ) : ℝ :=
  Real.logb 2 (3 * a) +
    kappa0 * Real.logb 2 (Real.exp 1 * max (mDagger : ℝ) (2 * Real.logb 2 (3 * x)))

/-- $\omega_a(x) := 1 + \log_D(12a\ln3) + \kappa_0\log_D(eW_a(x))$. -/
noncomputable def omegaA (D a x : ℕ) : ℝ :=
  1 + Real.logb D (12 * a * Real.log 3) + kappa0 * Real.logb D (Real.exp 1 * Wa a x)

/-- **The lemma of module `U_WIDTH3`** (proved). Statement in the written proof:
"Let $a \ge 1$, $b \ge 0$ be integers, $D \ge \max(8, 2b)$, $x \ge 1$. Let $Y$ be a set of integers $y \ge D(x+1)$ such that for each $y \in Y$
there is $m \ge 1$ with $\delta(m) \le x$ and $\lvert y - a2^m\rvert \le b(x+1)$. Then the length $w$ of a $D$-separated sequence contained in $Y$
satisfies $w < \omega_a(x)$."
$D$-separated sequence: $y^{(1)} < \cdots < y^{(w)}$ with $y^{(j+1)} \ge D(y^{(j)}+1)$. Here the indices start at 0: `y 0, …, y (w-1)`.
Differences from the written proof (on the stronger side): $b$ is a real $b \ge 0$ instead of an integer. The set $Y$ is written as a condition on each term of the sequence (equivalent).
All hypotheses: as stated, and Corollary 2.3 of Matveev (2000) (`F28a.gammaA_stmt` and the lower bound for $\lVert q\log_32\rVert$, $B = q$). -/
def width3_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ (D a : ℕ) (b : ℝ), 1 ≤ a → 0 ≤ b → 8 ≤ D → 2 * b ≤ (D : ℝ) → ∀ x : ℕ, 1 ≤ x →
  ∀ (w : ℕ) (y : ℕ → ℕ),
    (∀ i, i < w → D * (x + 1) ≤ y i ∧
      ∃ m : ℕ, 1 ≤ m ∧ delta2 m ≤ x ∧ |(y i : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1)) →
    (∀ i, i + 1 < w → D * (y i + 1) ≤ y (i + 1)) →
    (w : ℝ) < omegaA D a x

/-- The last part of the lemma of module `U_WIDTH3`: "$\omega_a$ is nondecreasing in $x$, and $\omega_a(x) = O(\log\log\log x)$."
$O$ means "there are constants $C$, $X$ such that for $x \ge X$". Matveev's hypothesis is not needed ($\kappa_0 > 0$ is the base lemma `one_le_kappa0`). -/
def width3_rate_stmt : Prop :=
  ∀ (D a : ℕ), 8 ≤ D → 1 ≤ a →
    Monotone (omegaA D a) ∧
    ∃ C X : ℝ, ∀ x : ℕ, X ≤ (x : ℝ) → omegaA D a x ≤ C * Real.log (Real.log (Real.log x))

/-! ## Lemmas `F28a.chainDio_stmt` and `F28a.chainDioInh_stmt` -/

/-- $g(t; a, c') := \log_D(12ac'\ln3) + \kappa_0\log_D\bigl(e(3 + t\log_2(2D))\bigr)$
($g_a(t) = g(t; a, 1)$). -/
noncomputable def gO (D t : ℕ) (a c' : ℝ) : ℝ :=
  Real.logb D (12 * a * c' * Real.log 3) +
    kappa0 * Real.logb D (Real.exp 1 * (3 + (t : ℝ) * Real.logb 2 (2 * D)))

/-- Condition (GW2\*): every $(y, x) \in H \cap F_D$ has some $m \ge 1$ with $\delta(m) \le x$ and
$\lvert y - a2^m\rvert \le b(x+1)$. (The numerical conditions $a \ge 1$, $0 \le b \le D/2$ are put among the hypotheses of the lemma.) -/
def CondGW2s (D a : ℕ) (b : ℝ) (H : ℕ → ℕ → Prop) : Prop :=
  ∀ y x, H y x → FD D y x → ∃ m : ℕ, 1 ≤ m ∧ delta2 m ≤ x ∧ |(y : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1)

/-- A condition of the type of lemma `F28a.chainDioInh_stmt` (cell form; its hypothesis written for each pair in $H \cap F_D$):
every $(y, x) \in H \cap F_D$ has integers $m, L \ge 0$ with $\lvert y - a2^m\rvert \le b(x+1)$ and
$\lvert 2^m - \gamma3^L\rvert \le c'x$. -/
def CondDIO (D a : ℕ) (b γ c' : ℝ) (H : ℕ → ℕ → Prop) : Prop :=
  ∀ y x, H y x → FD D y x → ∃ m L : ℕ,
    |(y : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1) ∧ |(2 : ℝ) ^ m - γ * (3 : ℝ) ^ L| ≤ c' * x

/-- **Lemma `F28a.chainDio_stmt`** (proved). Statement in the written proof:
"Let $D \ge 8$, let $a \ge 1$ be an integer, $0 \le b \le D/2$, and let $H$ satisfy condition (GW2\*). Take $x$ and $t$ as in the definition, and
let $\mathcal K := \{k \in [1, t] \mid (y_k(x), x) \in H\}$. Then every element of $\mathcal K$ except the largest is less than $g_a(t)$.
In particular, $\#\mathcal K \le g_a(t) + 1$."
Formulation (equivalent): stated for subsets `Ks` of $\mathcal K$ (as in `ChainSparse`; taking $\mathcal K$ itself gives the written proof's form).
"Every element except the largest is less than $g$" is written as "every `k` for which some `k' ∈ Ks` has `k < k'` is less than $g$".
Since $g_a(t) = $ `gO D t a 1` $> 0$, we have $1 + g_a = 1 + \max(0, g_a)$.
All hypotheses: as stated, and Corollary 2.3 of Matveev (2000) ($B = d$). `≺` does not occur. -/
def chainDio_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ (D a : ℕ) (b : ℝ), 8 ≤ D → 1 ≤ a → 0 ≤ b → b ≤ (D : ℝ) / 2 →
  ∀ H : ℕ → ℕ → Prop, CondGW2s D a b H →
  ∀ (x t : ℕ) (y : ℕ → ℕ), 1 ≤ t → IsChain D x t y →
  ∀ Ks : Finset ℕ, Ks ⊆ Finset.Icc 1 t → (∀ k ∈ Ks, H (y k) x) →
    (∀ k ∈ Ks, ∀ k' ∈ Ks, k < k' → (k : ℝ) < gO D t a 1) ∧
      (Ks.card : ℝ) ≤ 1 + max 0 (gO D t a 1)

/-- The part of lemma `F28a.chainDio_stmt` saying "in particular, $H$ is $D$-chain-sparse with rate $1 + g_a$ ($g_a(t) = O(\kappa_0\log t)$)". -/
def chainDio_cell_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ (D a : ℕ) (b : ℝ), 8 ≤ D → 1 ≤ a → 0 ≤ b → b ≤ (D : ℝ) / 2 →
  ∀ H : ℕ → ℕ → Prop, CondGW2s D a b H → ChainSparse D (fun t => 1 + max 0 (gO D t a 1)) H

/-- **Lemma `F28a.chainDioInh_stmt`** (proved). Statement in the written proof:
"Let $D \ge 8$, let $a \ge 1$ be an integer, $0 \le b \le D/2$, and let $\gamma > 0$, $c' > 0$ be reals. Take $x \ge 0$ and $t \ge 1$ such that the first long points
$y_1, \dots, y_t$ of $x$ are defined. Suppose each $k$ in $\mathcal K \subseteq [1, t]$ has integers $m_k \ge 0$, $L_k \ge 0$ with
$\lvert y_k - a2^{m_k}\rvert \le b(x+1)$ and $\lvert 2^{m_k} - \gamma3^{L_k}\rvert \le c'x$. Then every element of $\mathcal K$ except the largest
is less than $g(t; a, c')$. In particular, $\#\mathcal K \le 1 + g(t; a, c')$. (Independent of $\gamma$.)"
Adjustment (needed): the "in particular" becomes $\#\mathcal K \le 1 + \max(0, g(t; a, c'))$ ($g < 0$ happens when $c'$ is astronomically small,
and $\#\mathcal K = 1$ can always occur).
All hypotheses: as stated, and Corollary 2.3 of Matveev (2000) (used with $n = 2$, $(\alpha_1, \alpha_2) = (2, 3)$, $\Lambda = d\ln2 - p\ln3$,
$1 \le p \le d$, $B = d$; in `TransCh.matveev23_stmt`, $u = d$ and $v = -p$). `≺` does not occur. -/
def chainDioInh_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ (D a : ℕ) (b γ c' : ℝ), 8 ≤ D → 1 ≤ a → 0 ≤ b → b ≤ (D : ℝ) / 2 → 0 < γ → 0 < c' →
  ∀ (x t : ℕ) (y : ℕ → ℕ), 1 ≤ t → IsChain D x t y →
  ∀ (Ks : Finset ℕ) (m L : ℕ → ℕ), Ks ⊆ Finset.Icc 1 t →
    (∀ k ∈ Ks, |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m k - γ * (3 : ℝ) ^ L k| ≤ c' * x) →
    (∀ k ∈ Ks, ∀ k' ∈ Ks, k < k' → (k : ℝ) < gO D t a c') ∧
      (Ks.card : ℝ) ≤ 1 + max 0 (gO D t a c')

/-- "$g$ is increasing in $c'$" from the proof of `F28a.chain3T_stmt` (and increasing in $a$ and $t$; $a, c' > 0$, $D \ge 8$). -/
def gO_mono_stmt : Prop :=
  ∀ (D : ℕ), 8 ≤ D → ∀ (t t' : ℕ) (a a' c c' : ℝ), t ≤ t' → 0 < a → a ≤ a' → 0 < c → c ≤ c' →
    gO D t a c ≤ gO D t' a' c'

/-- The cell form of lemma `F28a.chainDioInh_stmt`: an $H$ satisfying `CondDIO` is $D$-chain-sparse with rate $1 + \max(0, g(t; a, c'))$
(from the count estimate and $g(t) = O(\kappa_0\log t)$). -/
def chainDioInh_cell_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ (D a : ℕ) (b γ c' : ℝ), 8 ≤ D → 1 ≤ a → 0 ≤ b → b ≤ (D : ℝ) / 2 → 0 < γ → 0 < c' →
  ∀ H : ℕ → ℕ → Prop, CondDIO D a b γ c' H →
    ChainSparse D (fun t => 1 + max 0 (gO D t a c')) H

/-! ## Lemma `F28a.chain3T_stmt` and corollary `F28a.chain3TEx_stmt` -/

/-- Condition (P3) (the numerical conditions $D \ge 8$, $a \ge 1$, $0 \le b \le D/2$, $c > 0$, and $\alpha, \beta$ nonzero and prime to 3,
are put among the hypotheses of the statement of the lemma): every $(y, x) \in H \cap F_D$ has integers $m, n, n' \ge 0$ with $\lvert y - a2^m\rvert \le b(x+1)$ and
$\lvert 2^m - \alpha3^n - \beta3^{n'}\rvert \le cx$. -/
def CondP3 (D a : ℕ) (b c : ℝ) (α β : ℤ) (H : ℕ → ℕ → Prop) : Prop :=
  ∀ y x, H y x → FD D y x → ∃ m n n' : ℕ,
    |(y : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m - α * (3 : ℝ) ^ n - β * (3 : ℝ) ^ n'| ≤ c * x

/-- The rate $\varphi(t) := K_\Delta + 3(1 + g(t; a, c + \mu M_\Delta)) + 2A^*_\Delta(1 + g(t; a, c)) + \lceil t/\Delta\rceil$
with the adjustment ($K_\Delta$ and $g$ replaced by their positive parts). $\Delta := \lceil\sqrt t\,\rceil$ (`ChainDio.Delta`),
$\mu := \max(\lvert\alpha\rvert, \lvert\beta\rvert)$, $M_\Delta := c(6(2D)^\Delta + 1)$,
$K_\Delta := \lceil\log_D(2a(c + \mu M_\Delta))\rceil$,
$A^*_\Delta := \log_3(\mu(1 + 6(2D)^\Delta)) + 1 + \log_3(3 + \Delta\log_2(2D))$. $\lceil t/\Delta\rceil$ is `Nat.ceil`.
The rate does not depend on $b$. This is the $\varphi_3(t; a, b, c, \alpha, \beta)$ used for `F28a.chain4T_stmt`. -/
noncomputable def phi3o (D a : ℕ) (c : ℝ) (α β : ℤ) (t : ℕ) : ℝ :=
  let Δ : ℕ := ChainDio.Delta t
  let μ : ℝ := max |(α : ℝ)| |(β : ℝ)|
  let M : ℝ := c * (6 * (2 * (D : ℝ)) ^ Δ + 1)
  let K : ℤ := ⌈Real.logb D (2 * a * (c + μ * M))⌉
  let Astar : ℝ := Real.logb 3 (μ * (1 + 6 * (2 * (D : ℝ)) ^ Δ)) + 1 +
    Real.logb 3 (3 + (Δ : ℝ) * Real.logb 2 (2 * D))
  max 0 (K : ℝ) + 3 * (1 + max 0 (gO D t a (c + μ * M))) +
    2 * Astar * (1 + max 0 (gO D t a c)) + (⌈(t : ℝ) / (Δ : ℝ)⌉₊ : ℝ)

/-- **Lemma `F28a.chain3T_stmt`** (proved). Statement in the written proof:
"If $H$ satisfies (P3), then $H$ is $D$-chain-sparse with rate $\varphi$. Since $\varphi(t) = O(\kappa_0\sqrt t\log t)$, $\varphi(t)/t \to 0$."
((P3): $D \ge 8$, an integer $a \ge 1$, $0 \le b \le D/2$, a real $c > 0$, nonzero integers $\alpha, \beta$ prime to 3.)
The rate is `phi3o D a c α β` (the adjusted form; $\varphi/t \to 0$ is part of `ChainSparse`).
"Prime to 3" is written `¬ 3 ∣ α` (which includes being nonzero).
All hypotheses: as stated, and Corollary 2.3 of Matveev (2000) (through lemma `F28a.chainDioInh_stmt`, only $n = 2$). `≺` does not occur. -/
def chain3T_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ (D a : ℕ) (b c : ℝ) (α β : ℤ), 8 ≤ D → 1 ≤ a → 0 ≤ b → b ≤ (D : ℝ) / 2 → 0 < c →
    ¬ (3 : ℤ) ∣ α → ¬ (3 : ℤ) ∣ β →
  ∀ H : ℕ → ℕ → Prop, CondP3 D a b c α β H → ChainSparse D (phi3o D a c α β) H

/-- $\mathcal H_3 := \{(2^m, x) \mid \exists n, n' \in \mathbb N : \lvert 2^m - 3^n - 3^{n'}\rvert \le x\}$. -/
def H3 (y x : ℕ) : Prop := ∃ m n n' : ℕ, y = 2 ^ m ∧ |(2 : ℤ) ^ m - 3 ^ n - 3 ^ n'| ≤ x

/-- **Corollary `F28a.chain3TEx_stmt`** (proved). Statement in the written proof:
"$\mathcal H_3$ … satisfies (P3) ($a = 1$, $b = 0$, $c = 1$, $\alpha = \beta = 1$) for every $D \ge 8$, so it is $D$-chain-sparse. So is any
subset of it. The same holds with the sign changed, $\lvert 2^m - 3^n + 3^{n'}\rvert \le x$ ($\alpha = 1$, $\beta = -1$), with $y$ relaxed to within $b(x+1)$ of $a2^m$,
and with the tolerance $cx$. Hence it may be added to the union of theorem `TransCh.transCh`."
Adjustment (minor): the relaxed form states $D \ge \max(8, 2b)$ (`2 * b ≤ D`). Definability by an existential formula is not put into the statement
(it has no effect on the barrier claim). "May be added to the union of `TransCh.transCh`" is `addCells_stmt`.
All hypotheses: as stated, and Corollary 2.3 of Matveev (2000).
The hypothesis of the second part is placed on all pairs of $H$ (`∀ y x, H y x → …`, not only on the pairs of $H \cap F_D$). As it stands, it has the same range as the written proof.
Placing it on the pairs of $H \cap F_D$ (`H y x → FD D y x → …`), as for the other lemmas (condition (P3) etc.), would make it slightly stronger and uniform in shape
(optional; the statement is not changed). -/
def chain3TEx_stmt : Prop :=
  MatveevCor23Hyp →
  (∀ D : ℕ, 8 ≤ D → ∀ H : ℕ → ℕ → Prop, (∀ y x, H y x → H3 y x) →
      ChainSparse D (phi3o D 1 1 1 1) H) ∧
  (∀ (D a : ℕ) (b c : ℝ) (s : ℤ), 8 ≤ D → 1 ≤ a → 0 ≤ b → 2 * b ≤ (D : ℝ) → 0 < c →
      (s = 1 ∨ s = -1) →
    ∀ H : ℕ → ℕ → Prop, (∀ y x, H y x → ∃ m n n' : ℕ, |(y : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1) ∧
        |(2 : ℝ) ^ m - (3 : ℝ) ^ n - s * (3 : ℝ) ^ n'| ≤ c * x) →
      ChainSparse D (phi3o D a c 1 s) H)

/-! ## Lemma `F28a.chain23_stmt` -/

/-- Condition (P23) (the numerical conditions $D \ge 8$, $a \ge 1$, $0 \le b \le D/2$, $c > 0$, $\alpha \ne 0$, $\beta$ odd, are put among
the hypotheses of the statement of the lemma): every $(y, x) \in H \cap F_D$ has integers $m, m', n \ge 0$ with $\lvert y - a2^m\rvert \le b(x+1)$,
$\lvert 2^m - \beta2^{m'} - \alpha3^n\rvert \le cx$, and either "$m' < m$" or "$m' = m$ and $\beta \ne 1$". -/
def CondP23 (D a : ℕ) (b c : ℝ) (α β : ℤ) (H : ℕ → ℕ → Prop) : Prop :=
  ∀ y x, H y x → FD D y x → ∃ m m' n : ℕ,
    |(y : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m - β * (2 : ℝ) ^ m' - α * (3 : ℝ) ^ n| ≤ c * x ∧
      (m' < m ∨ (m' = m ∧ β ≠ 1))

/-- $\eta_\beta := \inf_{u \ge 1}\lvert 1 - \beta2^{-u}\rvert$ (adjustment (needed): the original "the minimum exists" is false for $\beta < 0$, so it is
replaced by the infimum. If $\beta$ is odd, every term is positive; if $\beta > 0$, it is attained as a minimum, and if $\beta < 0$, then $\eta_\beta = 1$).
`u + 1` lets $u \ge 1$ range. The real `iInf` is the infimum of a family bounded below ($\ge 0$). -/
noncomputable def etaBetaO (β : ℤ) : ℝ := ⨅ u : ℕ, |1 - (β : ℝ) / (2 : ℝ) ^ (u + 1)|

/-- $C_\beta := (4 + \lvert\beta\rvert)/\eta_\beta$. -/
noncomputable def CBetaO (β : ℤ) : ℝ := (4 + |(β : ℝ)|) / etaBetaO β

/-- The rate $\varphi(t) := K_\Delta + 2(1 + g(t; a, c + \lvert\beta\rvert M_\Delta)) + \lceil t/\Delta\rceil
+ U^*_\Delta(1 + g(t; a2^{\lfloor U^*_\Delta\rfloor}, c))$ with the adjustment ($K_\Delta$ and $g$ replaced by their positive parts),
and with the coefficient $U^*_\Delta$ of the last term replaced by $\lfloor U^*_\Delta\rfloor^+ := \max(0, \lfloor U^*_\Delta\rfloor)$.
$\Delta := \lceil\sqrt t\,\rceil$, $M_\Delta := c(6C_\beta(2D)^\Delta + 1)$,
$K_\Delta := \lceil\log_D(2a(c + \lvert\beta\rvert M_\Delta)(1 + 2/\eta_\beta))\rceil$,
$U^*_\Delta := 2 + \log_2(\log_3(6C_\beta) + \Delta\log_3(2D))$.
Difference from the written proof (on the stronger side): $U^*_\Delta > 0$, so $\lfloor U^*_\Delta\rfloor^+ \le U^*_\Delta$, and the rate is at most the written proof's (adjusted) value.
The proof counts $\lfloor U^*_\Delta\rfloor$ values of $u$, so it goes through in this form as well. -/
noncomputable def phi23o (D a : ℕ) (c : ℝ) (β : ℤ) (t : ℕ) : ℝ :=
  let Δ : ℕ := ChainDio.Delta t
  let η : ℝ := etaBetaO β
  let M : ℝ := c * (6 * CBetaO β * (2 * (D : ℝ)) ^ Δ + 1)
  let K : ℤ := ⌈Real.logb D (2 * a * (c + |(β : ℝ)| * M) * (1 + 2 / η))⌉
  let U : ℝ := 2 + Real.logb 2 (Real.logb 3 (6 * CBetaO β) + (Δ : ℝ) * Real.logb 3 (2 * D))
  let Up : ℕ := (⌊U⌋).toNat
  max 0 (K : ℝ) + 2 * (1 + max 0 (gO D t a (c + |(β : ℝ)| * M))) + (⌈(t : ℝ) / (Δ : ℝ)⌉₊ : ℝ) +
    (Up : ℝ) * (1 + max 0 (gO D t ((a : ℝ) * (2 : ℝ) ^ Up) c))

/-- **Lemma `F28a.chain23_stmt`** (proved). Statement in the written proof:
"If $H$ satisfies (P23), then $H$ is $D$-chain-sparse with rate $\varphi$. $\varphi(t) = O(\kappa_0\sqrt t\log t)$."
((P23): $D \ge 8$, an integer $a \ge 1$, $0 \le b \le D/2$, a real $c > 0$, a nonzero integer $\alpha$, an odd $\beta$.)
The rate is `phi23o D a c β` ($\eta_\beta$ is the infimum `etaBetaO`, $g$ and $K_\Delta$ are positive parts, and the last coefficient is $\lfloor U^*_\Delta\rfloor^+$).
All hypotheses: as stated, and Corollary 2.3 of Matveev (2000) (through lemma `F28a.chainDioInh_stmt`). `≺` does not occur. -/
def chain23_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ (D a : ℕ) (b c : ℝ) (α β : ℤ), 8 ≤ D → 1 ≤ a → 0 ≤ b → b ≤ (D : ℝ) / 2 → 0 < c →
    α ≠ 0 → Odd β →
  ∀ H : ℕ → ℕ → Prop, CondP23 D a b c α β H → ChainSparse D (phi23o D a c β) H

/-! ## Lemma `F28a.chain4T_stmt` and corollary `F28a.chain4TEx_stmt` -/

/-- Condition (P4) (the numerical conditions $D \ge 8$, $a \ge 1$, $0 \le b \le D/2$, $c > 0$ are put among the hypotheses of the lemma):
every $(y, x) \in H \cap F_D$ has integers $m$ and $n_1 \le n_2 \le n_3$ with $\lvert y - a2^m\rvert \le b(x+1)$ and
$\lvert 2^m - 3^{n_1} - 3^{n_2} - 3^{n_3}\rvert \le cx$. -/
def CondP4 (D a : ℕ) (b c : ℝ) (H : ℕ → ℕ → Prop) : Prop :=
  ∀ y x, H y x → FD D y x → ∃ m n1 n2 n3 : ℕ, n1 ≤ n2 ∧ n2 ≤ n3 ∧
    |(y : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m - (3 : ℝ) ^ n1 - (3 : ℝ) ^ n2 - (3 : ℝ) ^ n3| ≤ c * x

/-- $\Delta := \lceil t^{1/4}\rceil$ ($t^{1/4} = \sqrt{\sqrt t}$). -/
noncomputable def Delta4 (t : ℕ) : ℕ := ⌈Real.sqrt (Real.sqrt t)⌉₊

/-- The rate $\varphi_4(t) := (1 + g(t; a, c)) + \varphi_3(t; a, b, c + M_\Delta, 1, 1) + \lceil t/\Delta\rceil
+ \lfloor A^\sharp_\Delta\rfloor\bigl(2(1 + g(t; a, c)) + \max_{1 \le A \le A^\sharp_\Delta}\varphi_3(t; a, b, c, 1 + 3^A, 1)\bigr)$ with
the adjustment ($g$ and $\varphi_3$ in their adjusted forms), and with "number × maximum" in the last term replaced by the sum over $A = 1, \dots, \lfloor A^\sharp_\Delta\rfloor$.
$\Delta := \lceil t^{1/4}\rceil$, $M_\Delta := c(6(2D)^\Delta + 1)$, $A^\sharp_\Delta := \log_3(12(2D)^\Delta)$.
Difference from the written proof (on the stronger side): every term is nonnegative and the sum is at most "number of terms × maximum", so the rate is at most the written proof's (adjusted) value.
The proof counts for each value of $A$, so the sum form comes out directly. -/
noncomputable def phi4o (D a : ℕ) (c : ℝ) (t : ℕ) : ℝ :=
  let Δ : ℕ := Delta4 t
  let M : ℝ := c * (6 * (2 * (D : ℝ)) ^ Δ + 1)
  let Asharp : ℝ := Real.logb 3 (12 * (2 * (D : ℝ)) ^ Δ)
  (1 + max 0 (gO D t a c)) + phi3o D a (c + M) 1 1 t + (⌈(t : ℝ) / (Δ : ℝ)⌉₊ : ℝ) +
    ∑ A ∈ Finset.Icc 1 ⌊Asharp⌋₊,
      (2 * (1 + max 0 (gO D t a c)) + phi3o D a c (1 + 3 ^ A) 1 t)

/-- **Lemma `F28a.chain4T_stmt`** (proved). Statement in the written proof:
"If $H$ satisfies (P4), then $H$ is $D$-chain-sparse with rate $\varphi_4$. $\varphi_4(t) = O(\kappa_0t^{3/4}\log t)$."
The rate is `phi4o D a c`. All hypotheses: $D \ge 8$, an integer $a \ge 1$, $0 \le b \le D/2$, a real $c > 0$, and Corollary 2.3 of Matveev (2000)
(through lemmas `F28a.chainDioInh_stmt` and `F28a.chain3T_stmt`). `≺` does not occur. -/
def chain4T_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ (D a : ℕ) (b c : ℝ), 8 ≤ D → 1 ≤ a → 0 ≤ b → b ≤ (D : ℝ) / 2 → 0 < c →
  ∀ H : ℕ → ℕ → Prop, CondP4 D a b c H → ChainSparse D (phi4o D a c) H

/-- $\mathcal H_4 := \{(2^m, x) \mid \exists n_1, n_2, n_3 : \lvert 2^m - 3^{n_1} - 3^{n_2} - 3^{n_3}\rvert \le x\}$. -/
def H4 (y x : ℕ) : Prop := ∃ m n1 n2 n3 : ℕ, y = 2 ^ m ∧ |(2 : ℤ) ^ m - 3 ^ n1 - 3 ^ n2 - 3 ^ n3| ≤ x

/-- **Corollary `F28a.chain4TEx_stmt`** (proved). Statement in the written proof: "$\mathcal H_4$ … satisfies (P4) ($a = 1$, $b = 0$,
$c = 1$), so it is $D$-chain-sparse. It may be added to the union of theorem `TransCh.transCh`." (Reordering $n_1, n_2, n_3$ gives the order in (P4).)
Subsets as well (on the stronger side; (P4) is a condition on each pair). -/
def chain4TEx_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ D : ℕ, 8 ≤ D → ∀ H : ℕ → ℕ → Prop, (∀ y x, H y x → H4 y x) → ChainSparse D (phi4o D 1 1) H

/-! ## The cells of corollary `F28a.transChEx_stmt` -/

/-- $\mathcal C''_{\mathrm{tol}} := \{(y, x) \mid \exists m, n : \lvert y - 2^m\rvert \le x \wedge \lvert 2^m - 3^n\rvert \le x\}$. -/
def CTolPP (y x : ℕ) : Prop := ∃ m n : ℕ, |(y : ℤ) - 2 ^ m| ≤ x ∧ |(2 : ℤ) ^ m - 3 ^ n| ≤ x

/-- $\mathcal C'_{\mathrm{tol}} := \{(3\cdot2^m - 1, x) \mid \exists n : \lvert 2^m - 3^n\rvert \le x\}$ ($y + 1 = 3\cdot2^m$). -/
def CTolP (y x : ℕ) : Prop := ∃ m n : ℕ, y + 1 = 3 * 2 ^ m ∧ |(2 : ℤ) ^ m - 3 ^ n| ≤ x

/-- $\mathcal C^+ := \{(2^m + 1, x) \mid m \ge 2,\ \exists n : \lvert 2^m - 3^n\rvert \le x\}$. -/
def CPlus (y x : ℕ) : Prop := ∃ m n : ℕ, 2 ≤ m ∧ y = 2 ^ m + 1 ∧ |(2 : ℤ) ^ m - 3 ^ n| ≤ x

/-- $\mathcal C^\natural := \{(2^m + 3^{n'}, x) \mid \exists n : \lvert 2^m - 3^n\rvert \le x,\ 3^{n'} \le x\}$. -/
def CNat (y x : ℕ) : Prop :=
  ∃ m n n' : ℕ, y = 2 ^ m + 3 ^ n' ∧ |(2 : ℤ) ^ m - 3 ^ n| ≤ x ∧ 3 ^ n' ≤ x

/-- $\mathcal C^\flat := \{(2^m + t - 1, x) \mid \exists n \ge 1 : t = V_2(3^n - 1),\ \lvert 2^m - 3^n\rvert \le x\}$
(with $n \ge 1$; $V_2(w) = 2^{\nu_2(w)}$ is the largest power of 2 dividing $w$). It is written as $y + 1 = 2^m + 2^{\nu_2(3^n - 1)}$. -/
def CFlat (y x : ℕ) : Prop :=
  ∃ m n : ℕ, 1 ≤ n ∧ y + 1 = 2 ^ m + 2 ^ padicValNat 2 (3 ^ n - 1) ∧ |(2 : ℤ) ^ m - 3 ^ n| ≤ x

/-- The property of $x_*$ in item 5 of corollary `F28a.transChEx_stmt`: "if $x \ge x_*$, then $4\log_3(\Gamma_0(x)(x+1)) \le x$".
To be read under the premise that `Gamma0` is a maximum (lemma `F28a.gammaB_stmt`): if the set is infinite and not bounded above, then `Gamma0 = 0`, and this property
may hold trivially. The statement that uses it (`cFlat_stmt`) assumes Matveev's hypothesis (through `F28a.gammaB_stmt`(c)), so there is no problem.
-/
def XStarProp (xs : ℕ) : Prop := ∀ x : ℕ, xs ≤ x → 4 * Real.logb 3 (Gamma0 x * (x + 1)) ≤ x

/-- **Items 1–4 of corollary `F28a.transChEx_stmt`** (proved). Statement in the written proof:
"For each of the following cells $H$, $H \cap F_D$ satisfies (GW2\*) for $D \ge 8$ ($a$, $b$ in parentheses). 1. $\mathcal C''_{\mathrm{tol}}$
($a = b = 1$) and any subset of it. 2. $\mathcal C'_{\mathrm{tol}}$ ($a = 3$, $b = 1$). 3. $\mathcal C^+$ ($a = b = 1$).
4. $\mathcal C^\natural$ and any subset of it ($a = b = 1$)."
Difference from the written proof (on the stronger side): 2 and 3 also for arbitrary subsets ((GW2\*) is a condition on each pair, so it is inherited; a remark in the written proof's proof).
All hypotheses: only $D \ge 8$ (Matveev is not needed: $\delta(m) \le \lvert 2^m - 3^n\rvert$ by definition). -/
def transChExCells_stmt : Prop :=
  ∀ D : ℕ, 8 ≤ D →
    (∀ H : ℕ → ℕ → Prop, (∀ y x, H y x → CTolPP y x) → CondGW2s D 1 1 H) ∧
    (∀ H : ℕ → ℕ → Prop, (∀ y x, H y x → CTolP y x) → CondGW2s D 3 1 H) ∧
    (∀ H : ℕ → ℕ → Prop, (∀ y x, H y x → CPlus y x) → CondGW2s D 1 1 H) ∧
    (∀ H : ℕ → ℕ → Prop, (∀ y x, H y x → CNat y x) → CondGW2s D 1 1 H)

/-- **Item 5 of corollary `F28a.transChEx_stmt`**. Statement in the written proof: "5. $\mathcal C^\flat \cap (\mathbb N \times [x_*, \infty))$ ($a = b = 1$). Here
$x_*$ is a number such that 'if $x \ge x_*$, then $4\log_3(\Gamma_0(x)(x+1)) \le x$' (it exists by lemma `F28a.gammaB_stmt`)."
Split into two: the existence of $x_*$, and (GW2\*) for every $x_*$ with that property.
All hypotheses: $D \ge 8$, and Corollary 2.3 of Matveev (2000) (through `F28a.gammaB_stmt`(c)). -/
def cFlat_stmt : Prop :=
  MatveevCor23Hyp →
    (∃ xs : ℕ, XStarProp xs) ∧
    ∀ D : ℕ, 8 ≤ D → ∀ xs : ℕ, XStarProp xs → CondGW2s D 1 1 (fun y x => CFlat y x ∧ xs ≤ x)

/-- A subset of one of the five cells of corollary `F28a.transChEx_stmt` (for $\mathcal C^\flat$, up to the whole cell without the restriction on $x$). -/
def ExCell (H : ℕ → ℕ → Prop) : Prop :=
  (∀ y x, H y x → CTolPP y x) ∨ (∀ y x, H y x → CTolP y x) ∨ (∀ y x, H y x → CPlus y x) ∨
    (∀ y x, H y x → CNat y x) ∨ (∀ y x, H y x → CFlat y x)

/-- **Conclusion of corollary `F28a.transChEx_stmt`**. Statement in the written proof: "Hence the barrier still holds when finitely many of these are added to theorem `TransCh.transCh` (and to the union in a further barrier theorem of the written proof).
Neither a hypothesis on $\prec$ nor the arguments of richness, shrinking and self-avoidance are needed. The remaining
$\mathcal C^\flat \cap (\mathbb N \times [0, x_*))$ is put into $\mathbb N \times X_0$."
That further barrier theorem is a separate result (not formalized here). $\mathcal C^\flat$ is taken whole (adding the part with $x < x_*$ to $X_0$ is done inside the proof).
All hypotheses: `≺` is transitive, well-founded and descends at every step (no waiting), $D \ge 8$, and Corollary 2.3 of Matveev (2000). It is not assumed that the cells, `G`, `H` are contained in `≺`.
The index types are all finite (possibly empty). -/
def transChEx_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ {R : ℕ → ℕ → Prop}, Y2U.Barrier R →
  ∀ D : ℕ, 8 ≤ D →
  ∀ {ιG ιH ιE : Type} [Fintype ιG] [Fintype ιH] [Fintype ιE]
    (G : ιG → ℕ → ℕ → Prop) (E K : ιG → ℕ), (∀ l, Good R (E l) (K l) (G l)) →
  ∀ (H : ιH → ℕ → ℕ → Prop) (φ : ιH → ℕ → ℝ), (∀ i, ChainSparse D (φ i) (H i)) →
  ∀ (He : ιE → ℕ → ℕ → Prop), (∀ j, ExCell (He j)) →
  ∀ (S : ℕ → Prop), SelfAvoid D S →
  ∀ X0 : Finset ℕ,
    ¬ ∀ y x, R y x → FD D y x →
        (∃ l, G l y x) ∨ (∃ i, H i y x) ∨ (∃ j, He j y x) ∨ S y ∨ x ∈ X0

/-! ## Supply of good relations -/

/-- **Lemma `F28a.gAut_stmt`** (proved). Statement in the written proof: "Suppose $R \subseteq \prec$ is recognized by an automaton with $N$ states in base $k \ge 2$,
and $D \ge k^{N+2}$ ($\prec$ is transitive, well-founded and descends at every step). Then $R \cap F_D$ is good."
To match the constants given by the proof ($(k^N, K_M)$-good for $k = 2^e$; vacuously good in the other bases), $E = k^N$ is made explicit and $K$ is written existentially
(stronger than the paper's "good"). Recognition is `RelRecognizedBy`, as in `Y2U` and in the accompanying paper (the word of the pair packed to minimal length, from the least significant digit).
All hypotheses: `≺` is transitive, well-founded and descends at every step (no waiting; `Y2U.Barrier`), $RA \subseteq \prec$, base $k \ge 2$ (any of: a power of 2, odd, or even
and not a power of 2), $D \ge k^{N+2}$. **Only here is $RA \subseteq \prec$ assumed.** -/
def gAut_stmt : Prop :=
  ∀ {R : ℕ → ℕ → Prop}, Y2U.Barrier R →
  ∀ {τ : Type v} [Fintype τ] {k : ℕ}, 2 ≤ k →
  ∀ {RA : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k RA N →
    (∀ y x, RA y x → R y x) →
  ∀ D : ℕ, k ^ (Fintype.card τ + 2) ≤ D →
    ∃ Kc : ℕ, Good R (k ^ Fintype.card τ) Kc (fun y x => RA y x ∧ FD D y x)

/-- **Lemma `F28a.gPow_stmt`** (proved). Statement in the written proof: "Fix $a \ge 1$.
$\{(y, x) \mid y \in a\cdot2^{\mathbb N}\}$ is $(1, K_a)$-good, where $K_a := \max_n T^n(a)$ (finite by well-foundedness and every-step descent)."
$K_a$ is written existentially. As a proposition this is **weaker** than the written proof's form with the concrete value $K_a = \max_n T^n(a)$ (the existential form follows from the concrete form,
but not conversely). For the downstream `F28a.addCells_stmt` (`addCells_stmt`) the existential form suffices. All hypotheses: `≺` is well-founded and descends at every step (transitivity is not used,
and neither is the induction hypothesis $\mathrm{Exc}_C$). -/
def gPow_stmt : Prop :=
  ∀ {R : ℕ → ℕ → Prop}, WellFounded R → (∀ n, 2 < n → R (T n) n) →
  ∀ a : ℕ, 1 ≤ a → ∃ Ka : ℕ, Good R 1 Ka (fun y _ => ∃ m : ℕ, y = a * 2 ^ m)

/-! ## 2-adic richness and family lemmas -/

/-- "$Z$ is 2-adically rich": there are $c \in \mathbb N$ and $r_0 \in \mathbb Z$ such that for all $j \ge c$ and
all $r$ with $r \equiv r_0 \pmod{2^c}$, there is $z \in Z$ with $z \equiv r \pmod{2^j}$. -/
def Rich2 (Z : ℕ → Prop) : Prop :=
  ∃ (c : ℕ) (r0 : ℤ), ∀ j : ℕ, c ≤ j → ∀ r : ℤ, r ≡ r0 [ZMOD 2 ^ c] →
    ∃ z : ℕ, Z z ∧ (z : ℤ) ≡ r [ZMOD 2 ^ j]

/-- "$M$ is 2-adically dense in a class": for some $c, r_1$, for all $j \ge c$ and $r' \equiv r_1 \pmod{2^c}$,
$M \cap (r' + 2^j\mathbb Z) \ne \emptyset$. -/
def ClassDense2 (M : ℕ → Prop) : Prop :=
  ∃ (c : ℕ) (r1 : ℤ), ∀ j : ℕ, c ≤ j → ∀ r' : ℤ, r' ≡ r1 [ZMOD 2 ^ c] →
    ∃ n : ℕ, M n ∧ (n : ℤ) ≡ r' [ZMOD 2 ^ j]

/-- "$M$ is thick": for each $d \ge 1$ there is $\rho \in \{0, \dots, d-1\}$ such that
$M^{(d,\rho)} := \{(m - \rho)/d \mid m \in M,\ m \equiv \rho \pmod d,\ m \ge \rho\}$ is 2-adically dense in a class. -/
def Thick (M : ℕ → Prop) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ ρ : ℕ, ρ < d ∧
    ClassDense2 (fun r => ∃ m : ℕ, M m ∧ m % d = ρ ∧ r = (m - ρ) / d)

/-- **Lemma `F28a.rich_stmt`** (proved). Statement in the written proof: "Let $C, x \in \mathbb N$, and suppose $\downarrow x$ contains a 2-adically
rich subset $Z$. Then it is not the case that $\mathrm{Exc}_C(z)$ holds for all $z$ in $\downarrow x$. (Transitivity and well-foundedness are
not used.)" All hypotheses: `R` is an arbitrary relation (none of transitivity, well-foundedness, every-step descent is used). The proof uses the Terras bijection. -/
def rich_stmt : Prop :=
  ∀ (R : ℕ → ℕ → Prop) (C x : ℕ) (Z : ℕ → Prop), (∀ z, Z z → R z x) → Rich2 Z →
    ¬ ∀ z, R z x → Y2U.Exc C z

/-- **The lemma of module `U_K3`** (proved). Statement in the written proof: "Let $C, x \in \mathbb N$, $\gamma \in \mathbb Z$,
$\beta \in \mathbb Z \setminus \{0\}$, let $M \subseteq \mathbb N$ be 2-adically dense in a class, and let $(\varepsilon_n)_{n \in M}$ be integers such that for each $j$,
$2^j \mid \varepsilon_n$ for all but finitely many $n \in M$. If $z_n := \gamma + \beta3^n + \varepsilon_n \in \downarrow x$ ($n \in M$), then
$\mathrm{Exc}_C$ on $\downarrow x$ fails. (Transitivity and well-foundedness are not used.)"
$z_n$ is written as a natural number (an element of $\downarrow x$) that equals $\gamma + \beta3^n + \varepsilon_n$ as an integer.
All hypotheses: as stated. `R` is an arbitrary relation. -/
def k3_stmt : Prop :=
  ∀ (R : ℕ → ℕ → Prop) (C x : ℕ) (γ β : ℤ), β ≠ 0 →
  ∀ M : ℕ → Prop, ClassDense2 M →
  ∀ ε : ℕ → ℤ, (∀ j : ℕ, Set.Finite {n : ℕ | M n ∧ ¬ (2 : ℤ) ^ j ∣ ε n}) →
  ∀ z : ℕ → ℕ, (∀ n, M n → (z n : ℤ) = γ + β * 3 ^ n + ε n) → (∀ n, M n → R (z n) x) →
    ¬ ∀ w, R w x → Y2U.Exc C w

/-- **The lemma of module `U_K2`** (proved). Statement in the written proof: "Let $\prec$ be transitive with
$T(n) \prec n$ for $n > 2$ (well-foundedness is not used). Let $C, x \in \mathbb N$ with $\mathrm{Exc}_C(z)$ for all $z$ in $\downarrow x$.
Let $a \ge 1$, $\gamma \in \mathbb Z$, $M \subseteq \mathbb N$ thick, and $z_m := \gamma + a2^m \in \downarrow x$ for $m \in M$. Then $\gamma = 0$."
All hypotheses: `≺` is transitive and descends at every step (well-foundedness is not used). The proof uses the drift theorem of the accompanying paper
(`AutoWF2e.no_bounded_upward_drift`, $b = 1$) and the shadow lemma (`Drift2.shadow`). -/
def k2_stmt : Prop :=
  ∀ {R : ℕ → ℕ → Prop}, (∀ x y z, R x y → R y z → R x z) → (∀ n, 2 < n → R (T n) n) →
  ∀ C x : ℕ, (∀ z, R z x → Y2U.Exc C z) →
  ∀ a : ℕ, 1 ≤ a → ∀ (γ : ℤ) (M : ℕ → Prop), Thick M →
  ∀ z : ℕ → ℕ, (∀ m, M m → (z m : ℤ) = γ + a * 2 ^ m) → (∀ m, M m → R (z m) x) → γ = 0

/-! ## Relations of bounded width -/

/-- "The $D$-geometric width of the relation $F$ is at most $W$": for every $x$, the fiber $F_x$ contains no $D$-separated sequence of length $W + 1$.
Here it is written as "every $D$-separated sequence in a fiber (`y 0, …, y (w-1)`, $y_{i+1} \ge D(y_i + 1)$) has length $w \le W$". -/
def GeomWidthLe (D W : ℕ) (F : ℕ → ℕ → Prop) : Prop :=
  ∀ (x w : ℕ) (y : ℕ → ℕ), (∀ i, i < w → F (y i) x) → (∀ i, i + 1 < w → D * (y i + 1) ≤ y (i + 1)) →
    w ≤ W

/-- The remark after the definition of chain-sparse: "a relation of $D$-geometric width at most $W$ is chain-sparse with rate $W$ (chains are $D$-separated)" (proved).
All hypotheses: none ($D$ is an arbitrary natural number; the $D$-separation of chains comes from the definition of `IsChain`). -/
def width_chainSparse_stmt : Prop :=
  ∀ (D W : ℕ) (F : ℕ → ℕ → Prop), GeomWidthLe D W F → ChainSparse D (fun _ => (W : ℝ)) F

/-! ## Self-avoidance -/

/-- **Lemma `F28a.win_stmt`** (proved). Statement in the written proof: "Let $D \ge 8$ be an integer. If the first long point $y'$ of $y$ is defined, then
$D(y+1) \le y' \le 1.5D(y+1) - 1$." The upper bound is written over the integers as $2y' + 2 \le 3D(y+1)$ (equivalent). The base lemma `firstLong_win` gives the upper bound. -/
def win_stmt : Prop :=
  ∀ D : ℕ, 8 ≤ D → ∀ y y' : ℕ, Y2U.FirstLong D y' y → D * (y + 1) ≤ y' ∧ 2 * y' + 2 ≤ 3 * D * (y + 1)

/-- $W := \bigl[\tfrac{1-\varepsilon}{1+\varepsilon}D,\ \tfrac{1+\varepsilon}{1-\varepsilon}\cdot1.5D(1 + 1/y_0)\bigr]$. -/
noncomputable def winW (D : ℕ) (ε y0 : ℝ) : Set ℝ :=
  Set.Icc ((1 - ε) / (1 + ε) * D) ((1 + ε) / (1 - ε) * (3 / 2 * D * (1 + 1 / y0)))

/-- Condition $(\dagger_A)$: $(a'/a)2^j \notin W$ for all $a, a' \in A$ and $j \in \mathbb Z$. -/
def DaggerA (D : ℕ) (ε y0 : ℝ) (A : Finset ℝ) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, ∀ j : ℤ, a' / a * (2 : ℝ) ^ j ∉ winW D ε y0

/-- $S_A := \{y \ge y_0 \mid \exists a \in A,\ m \in \mathbb N : \lvert y - a2^m\rvert \le \varepsilon y\}$. -/
def SAset (ε y0 : ℝ) (A : Finset ℝ) (y : ℕ) : Prop :=
  y0 ≤ (y : ℝ) ∧ ∃ a ∈ A, ∃ m : ℕ, |(y : ℝ) - a * (2 : ℝ) ^ m| ≤ ε * y

/-- **Lemma `F28a.saPow_stmt`** (proved) and the first half of **the family corollary of `F28a.saPow_stmt`** (proved).
Statement in the written proof: "Let $D \ge 8$ be an integer, $0 < \varepsilon < 1$, $y_0 \ge 1$, and $A$ a finite set of positive integers. … Assume condition $(\dagger_A)$.
Then $S_A$ is self-avoiding (with respect to $D$)." the family corollary of `F28a.saPow_stmt`: "Lemma `F28a.saPow_stmt` also holds with $a$ replaced by an arbitrary positive real $\lambda$
(the proof uses only ratios)."
Difference from the written proof (on the stronger side): $A$ is a finite set of positive reals from the start (the proof of `F28a.saPow_stmt` uses only the ratios $a'2^{m'}/(a2^m)$, so it
goes through unchanged; a single $\lambda$ of the family corollary of `F28a.saPow_stmt` is $A = \{\lambda\}$). $y_0$ is real.
All hypotheses: as stated. `≺` does not occur (self-avoidance is determined by $T$ and $D$ alone). -/
def saPow_stmt : Prop :=
  ∀ D : ℕ, 8 ≤ D → ∀ ε y0 : ℝ, 0 < ε → ε < 1 → 1 ≤ y0 →
  ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) → DaggerA D ε y0 A → SelfAvoid D (SAset ε y0 A)

/-- The example ($A = \{a\}$) for `F28a.saPow_stmt` and the family corollary of `F28a.saPow_stmt`: "if $\varepsilon \le 0.01$, $y_0 \ge 100$, and $D = 9\cdot2^s$ ($s \ge 0$), then
$W \subseteq [0.980D, 1.546D] \subset (2^{s+3}, 2^{s+4})$, so $(\dagger_{\{a\}})$ holds." $a$ is a positive real $\lambda$ (the family corollary of `F28a.saPow_stmt`). -/
def saPowEx_stmt : Prop :=
  ∀ (s : ℕ) (lam ε y0 : ℝ), 0 < lam → 0 < ε → ε ≤ 1 / 100 → 100 ≤ y0 →
    DaggerA (9 * 2 ^ s) ε y0 {lam}

/-- A cell given by a condition on each pair (the $H_i$ of corollary `F28a.transChSA_stmt`). `bOK b` is an additional condition on the tolerance width $b$
(no condition for `F28a.transChSA_stmt`; $b \le D/2$ for the corollary with fixed $D$). There are eight types: (GW2\*), the type of `F28a.chainDioInh_stmt`, (P3), (P23), (P4),
and the three mirror images in `ChainDio` (`ChainDio.CondDIOp`, `CondP3p`, `CondP23p`). -/
def PairCellIf (D : ℕ) (bOK : ℝ → Prop) (H : ℕ → ℕ → Prop) : Prop :=
  (∃ (a : ℕ) (b : ℝ), 1 ≤ a ∧ 0 ≤ b ∧ bOK b ∧ CondGW2s D a b H) ∨
  (∃ (a : ℕ) (b γ c' : ℝ), 1 ≤ a ∧ 0 ≤ b ∧ bOK b ∧ 0 < γ ∧ 0 < c' ∧ CondDIO D a b γ c' H) ∨
  (∃ (a : ℕ) (b c : ℝ) (α β : ℤ), 1 ≤ a ∧ 0 ≤ b ∧ bOK b ∧ 0 < c ∧ ¬ (3 : ℤ) ∣ α ∧ ¬ (3 : ℤ) ∣ β ∧
      CondP3 D a b c α β H) ∨
  (∃ (a : ℕ) (b c : ℝ) (α β : ℤ), 1 ≤ a ∧ 0 ≤ b ∧ bOK b ∧ 0 < c ∧ α ≠ 0 ∧ Odd β ∧
      CondP23 D a b c α β H) ∨
  (∃ (a : ℕ) (b c : ℝ), 1 ≤ a ∧ 0 ≤ b ∧ bOK b ∧ 0 < c ∧ CondP4 D a b c H) ∨
  (∃ (a : ℕ) (b γ c' : ℝ), 1 ≤ a ∧ 0 ≤ b ∧ bOK b ∧ 0 < γ ∧ 0 < c' ∧ ChainDio.CondDIOp D a b γ c' H) ∨
  (∃ (a : ℕ) (b c : ℝ) (α β : ℤ), 1 ≤ a ∧ 0 ≤ b ∧ bOK b ∧ 0 < c ∧ Odd α ∧ Odd β ∧
      ChainDio.CondP3p D a b c α β H) ∨
  (∃ (a : ℕ) (b c : ℝ) (α β : ℤ), 1 ≤ a ∧ 0 ≤ b ∧ bOK b ∧ 0 < c ∧ α ≠ 0 ∧ ¬ (3 : ℤ) ∣ β ∧
      ChainDio.CondP23p D a b c α β H)

/-- **Corollary `F28a.transChSA_stmt`** (proved) and the second half of **the family corollary of `F28a.saPow_stmt`**.
Statement in the written proof: "Let $\prec$ be transitive and well-founded with $T(n) \prec n$ for all $n > 2$. There is no $D_0 \ge 8$ with
$\prec \cap F_{D_0} \subseteq G_1 \cup \cdots \cup G_r \cup H_1 \cup \cdots \cup H_s \cup R_1 \cup \cdots \cup R_p \cup (\mathbb N \times X_0)$,
where each $G_l$ is a good relation, each $H_i$ satisfies one of (GW2\*), (P3), (P23) on $H_i \cap F_{D_0}$ with constants
$a_i, b_i, c_i, \alpha_i, \beta_i$, or has bounded $D_0$-geometric width, $X_0$ is finite, and, for a single integer $a \ge 1$, each $R_j$ satisfies
$R_j \cap F_{D_0} \subseteq \{(y, x) \mid \exists m : \lvert y - a2^m\rvert \le b'_j(x+1)\}$ (with constants $b'_j \ge 0$). It is not assumed that $G_l$, $H_i$, $R_j$ are
contained in $\prec$." the family corollary of `F28a.saPow_stmt`: "This also holds with $a$ replaced by an arbitrary positive real $\lambda$."
Differences from the written proof (on the stronger side): (1) $a$ is a positive real $\lambda$ (the family corollary of `F28a.saPow_stmt`). (2) (P4), the type of `F28a.chainDioInh_stmt`, and the three mirror images in `ChainDio`
are added to the types of $H_i$ (each of them is proved for every $D \ge 8$ and $b \le D/2$). (3) No upper bound is put on $b_i$
(not needed, since $D$ is taken to be at least $2\max b_i$).
All hypotheses: `≺` is transitive, well-founded and descends at every step (no waiting), $D_0 \ge 8$, and Corollary 2.3 of Matveev (2000) (through the chain-sparseness of the $H_i$).
The index types are all finite (possibly empty). -/
def transChSA_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ {R : ℕ → ℕ → Prop}, Y2U.Barrier R →
  ∀ D0 : ℕ, 8 ≤ D0 →
  ∀ {ιG ιH ιW ιS : Type} [Fintype ιG] [Fintype ιH] [Fintype ιW] [Fintype ιS]
    (G : ιG → ℕ → ℕ → Prop) (E K : ιG → ℕ), (∀ l, Good R (E l) (K l) (G l)) →
  ∀ (H : ιH → ℕ → ℕ → Prop), (∀ i, PairCellIf D0 (fun _ => True) (H i)) →
  ∀ (Wc : ιW → ℕ → ℕ → Prop) (Wd : ιW → ℕ), (∀ i, GeomWidthLe D0 (Wd i) (Wc i)) →
  ∀ (lam : ℝ), 0 < lam →
  ∀ (Rs : ιS → ℕ → ℕ → Prop) (bs : ιS → ℝ), (∀ j, 0 ≤ bs j) →
    (∀ j y x, Rs j y x → FD D0 y x → ∃ m : ℕ, |(y : ℝ) - lam * (2 : ℝ) ^ m| ≤ bs j * (x + 1)) →
  ∀ X0 : Finset ℕ,
    ¬ ∀ y x, R y x → FD D0 y x →
        (∃ l, G l y x) ∨ (∃ i, H i y x) ∨ (∃ i, Wc i y x) ∨ (∃ j, Rs j y x) ∨ x ∈ X0

/-! ## Theorem `F28a.transChM_stmt` and the lemma of module `U_TRSHORT` -/

/-- **Theorem `F28a.transChM_stmt`** (proved). Statement in the written proof:
"In theorem `TransCh.transCh`, replace $F_{\mathrm{sa}}$ by $F_1 \cup \cdots \cup F_p$, where $F_i \subseteq S_i \times \mathbb N$ and each $S_i$ is self-avoiding
(the union $\bigcup S_i$ need not be self-avoiding). Moreover, suppose that the number of transitions
$\tau_t(x) := \#\{k \in [1, t-1] \mid \exists i \ne j : (y_k(x), x) \in F_i,\ (y_{k+1}(x), x) \in F_j\}$ satisfies $\tau_t(x) \le \psi(t)$ for some $\psi$ with $\psi(t)/t \to 0$,
for all $x$ and all $t$ for which $y_1, \dots, y_t$ are defined. Then there is no cover."
Formulation (equivalent): the number of transitions is written, as in `ChainSparse`, as "the size of subsets of `[1, t-1]` consisting only of transition indices".
$F_i \subseteq S_i \times \mathbb N$ is kept as in the written proof (replacing $F_i$ by $S_i \times \mathbb N$ would strengthen the transition hypothesis, so it is not replaced).
All hypotheses: `≺` is transitive, well-founded and descends at every step (no waiting), $D \ge 8$. Matveev is not needed. The index types are all finite (possibly empty). -/
def transChM_stmt : Prop :=
  ∀ {R : ℕ → ℕ → Prop}, Y2U.Barrier R →
  ∀ D : ℕ, 8 ≤ D →
  ∀ {ιG ιH ιF : Type} [Fintype ιG] [Fintype ιH] [Fintype ιF]
    (G : ιG → ℕ → ℕ → Prop) (E K : ιG → ℕ), (∀ l, Good R (E l) (K l) (G l)) →
  ∀ (H : ιH → ℕ → ℕ → Prop) (φ : ιH → ℕ → ℝ), (∀ i, ChainSparse D (φ i) (H i)) →
  ∀ (S : ιF → ℕ → Prop), (∀ i, SelfAvoid D (S i)) →
  ∀ (F : ιF → ℕ → ℕ → Prop), (∀ i y x, F i y x → S i y) →
  ∀ ψ : ℕ → ℝ, Filter.Tendsto (fun t : ℕ => ψ t / (t : ℝ)) Filter.atTop (nhds 0) →
    (∀ (x t : ℕ) (y : ℕ → ℕ), 1 ≤ t → IsChain D x t y →
      ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 (t - 1) →
        (∀ k ∈ s, ∃ i j, i ≠ j ∧ F i (y k) x ∧ F j (y (k + 1)) x) → (s.card : ℝ) ≤ ψ t) →
  ∀ X0 : Finset ℕ,
    ¬ ∀ y x, R y x → FD D y x →
        (∃ l, G l y x) ∨ (∃ i, H i y x) ∨ (∃ i, F i y x) ∨ x ∈ X0

/-- **The lemma of module `U_TRSHORT`** (proved). Statement in the written proof:
"Let $D \ge 8$ be an integer, $0 \le b \le D/2$, and $A$ a finite set of odd positive integers with $\max A < 9\min A$. If the first long points $y_k, y_{k+1}$
($k \ge 1$) of $x$ satisfy $\lvert y_k - a2^m\rvert \le b(x+1)$ and $\lvert y_{k+1} - a'2^{m'}\rvert \le b(x+1)$ ($a, a' \in A$, $m, m' \in \mathbb N$), then
the wait $s := j_0(y_k)$ satisfies $s \ge \tfrac12(k\log_2D - \log_2(2a(2D+1)(b+1)))$."
Difference from the written proof (on the stronger side): the set $A$ is removed, and only the condition on the two coefficients used, "$a, a'$ odd and $a' < 9a$", is imposed (it follows from $a, a' \in A$ and
$\max A < 9\min A$; this is all that part (3) of the proof uses). The wait $s$ is quantified as the number of steps of `FirstLong` ($T^s(y_k) = y_{k+1}$,
$T^s(y_k) \ge D(y_k + 1)$, and $T^i(y_k) < D(y_k + 1)$ for $i < s$; it is unique, being minimal).
All hypotheses: as stated. Neither `≺` nor Matveev occurs. -/
def trShort_stmt : Prop :=
  ∀ (D : ℕ) (b : ℝ), 8 ≤ D → 0 ≤ b → b ≤ (D : ℝ) / 2 →
  ∀ (a a' : ℕ), Odd a → Odd a' → a' < 9 * a →
  ∀ (x t : ℕ) (y : ℕ → ℕ), IsChain D x t y → ∀ k : ℕ, 1 ≤ k → k + 1 ≤ t →
  ∀ m m' : ℕ, |(y k : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1) →
    |(y (k + 1) : ℝ) - a' * (2 : ℝ) ^ m'| ≤ b * (x + 1) →
  ∀ s : ℕ, y (k + 1) = T^[s] (y k) → D * (y k + 1) ≤ T^[s] (y k) →
    (∀ i, i < s → T^[i] (y k) < D * (y k + 1)) →
    ((k : ℝ) * Real.logb 2 D - Real.logb 2 (2 * a * (2 * D + 1) * (b + 1))) / 2 ≤ s

/-! ## The corollaries on additive cells (the claim of `R3/F28a`) -/

/-- **Corollary `F28a.addCells_stmt` (fixed $D$)** ("covering by a union of chain-sparse cells, good relations, self-avoiding cells and a finite set does not break the barrier
of every-step descent. Additive cells: `F28a.chain3T_stmt`, `F28a.chain23_stmt`, `F28a.chain4T_stmt`, …". It combines theorem `TransCh.transCh` with `F28a.gAut_stmt` and `F28a.gPow_stmt`,
`F28a.chainDio_stmt` and `F28a.transChEx_stmt`, `F28a.chainDioInh_stmt`, `F28a.chain3T_stmt`, `F28a.chain23_stmt`, `F28a.chain4T_stmt`, the mirror images in `ChainDio`, and the remark on width.
Proved from the individual lemmas and `TransCh.transCh`). Statement:
"Let $\prec$ be transitive, well-founded and descending at every step. There is no $D \ge 8$ for which $\prec \cap F_D$ is contained in a finite union of: good relations $G_l$,
automatic relations $RA_l \subseteq \prec$ (base $k_l \ge 2$, $N_l$ states, $D \ge k_l^{N_l+2}$), sets of powers $a_j2^{\mathbb N}$, $D$-chain-sparse $H_i$,
cells given by conditions on each pair (eight types, $b \le D/2$), the five cells of `F28a.transChEx_stmt`, relations of bounded $D$-geometric width, $S \times \mathbb N$ for self-avoiding $S$,
and $\mathbb N \times X_0$ ($X_0$ finite)."
Automatic relations and sets of powers enter as good relations via `F28a.gAut_stmt` and `F28a.gPow_stmt`. The self-avoiding part may include $S_A$ of `F28a.saPow_stmt`
(under $(\dagger_A)$). The form that adds a single class $\lambda2^{\mathbb Z}$ by changing $D$ is `addCellsSA_stmt`.
All hypotheses: `≺` is transitive, well-founded and descends at every step (no waiting), $D \ge 8$, and Corollary 2.3 of Matveev (2000). It is not assumed that the cells, `G`, `H` are contained in `≺`
(only $RA_l \subseteq \prec$ is assumed). The cells are not assumed to be automatic. The index types are all finite (possibly empty). -/
def addCells_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ {R : ℕ → ℕ → Prop}, Y2U.Barrier R →
  ∀ D : ℕ, 8 ≤ D →
  ∀ {ιG ιA ιP ιH ιC ιE ιW : Type} [Fintype ιG] [Fintype ιA] [Fintype ιP] [Fintype ιH]
    [Fintype ιC] [Fintype ιE] [Fintype ιW]
    (G : ιG → ℕ → ℕ → Prop) (E K : ιG → ℕ), (∀ l, Good R (E l) (K l) (G l)) →
  ∀ {τ : ιA → Type v} [∀ l, Fintype (τ l)] {k : ιA → ℕ}, (∀ l, 2 ≤ k l) →
  ∀ {RA : ιA → ℕ → ℕ → Prop} {N : ∀ l, DFA (ℕ × ℕ) (τ l)},
    (∀ l, RelRecognizedBy (k l) (RA l) (N l)) → (∀ l y x, RA l y x → R y x) →
    (∀ l, k l ^ (Fintype.card (τ l) + 2) ≤ D) →
  ∀ (ap : ιP → ℕ), (∀ j, 1 ≤ ap j) →
  ∀ (H : ιH → ℕ → ℕ → Prop) (φ : ιH → ℕ → ℝ), (∀ i, ChainSparse D (φ i) (H i)) →
  ∀ (Hc : ιC → ℕ → ℕ → Prop), (∀ i, PairCellIf D (fun b => b ≤ (D : ℝ) / 2) (Hc i)) →
  ∀ (He : ιE → ℕ → ℕ → Prop), (∀ i, ExCell (He i)) →
  ∀ (Wc : ιW → ℕ → ℕ → Prop) (Wd : ιW → ℕ), (∀ i, GeomWidthLe D (Wd i) (Wc i)) →
  ∀ (S : ℕ → Prop), SelfAvoid D S →
  ∀ X0 : Finset ℕ,
    ¬ ∀ y x, R y x → FD D y x →
        (∃ l, G l y x) ∨ (∃ l, RA l y x) ∨ (∃ j, ∃ m : ℕ, y = ap j * 2 ^ m) ∨ (∃ i, H i y x) ∨
        (∃ i, Hc i y x) ∨ (∃ i, He i y x) ∨ (∃ i, Wc i y x) ∨ S y ∨ x ∈ X0

/-- **Corollary `F28a.addCellsSA_stmt` (form with $D$ changed)** ("additive cells: … `F28a.transChSA_stmt` (a single class $\lambda2^{\mathbb Z}$),
the family corollary of `F28a.saPow_stmt` (families with odd denominators)". It adds the cells of `F28a.gAut_stmt`, `F28a.gPow_stmt` and `F28a.transChEx_stmt` to the proof of corollary `F28a.transChSA_stmt` (which changes $D$ to $D := 9\cdot2^s$) and to the family corollary of `F28a.saPow_stmt`.
Proved in the same way as `F28a.transChSA_stmt`). Statement:
"Let $\prec$ be transitive, well-founded and descending at every step. There is no $D_0 \ge 8$ for which $\prec \cap F_{D_0}$ is contained in a finite union of: good relations $G_l$,
automatic relations $RA_l \subseteq \prec$ (arbitrary base $k_l \ge 2$ and number of states; no condition on $D_0$), sets of powers $a_j2^{\mathbb N}$, cells given by conditions on each pair
(eight types, no upper bound on $b$), the five cells of `F28a.transChEx_stmt`, relations of bounded $D_0$-geometric width, relations $R_j$ near a single class $\lambda2^{\mathbb Z}$ ($\lambda > 0$)
($R_j \cap F_{D_0} \subseteq \{\exists m : \lvert y - \lambda2^m\rvert \le b'_j(x+1)\}$), and $\mathbb N \times X_0$."
General chain-sparse relations and general self-avoiding sets are not included (chain-sparseness and self-avoidance are not monotone in $D$).
All hypotheses: `≺` is transitive, well-founded and descends at every step (no waiting), $D_0 \ge 8$, and Corollary 2.3 of Matveev (2000). Apart from $RA_l \subseteq \prec$, it is not assumed
that the cells are contained in `≺`. The index types are all finite (possibly empty). -/
def addCellsSA_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ {R : ℕ → ℕ → Prop}, Y2U.Barrier R →
  ∀ D0 : ℕ, 8 ≤ D0 →
  ∀ {ιG ιA ιP ιC ιE ιW ιS : Type} [Fintype ιG] [Fintype ιA] [Fintype ιP] [Fintype ιC]
    [Fintype ιE] [Fintype ιW] [Fintype ιS]
    (G : ιG → ℕ → ℕ → Prop) (E K : ιG → ℕ), (∀ l, Good R (E l) (K l) (G l)) →
  ∀ {τ : ιA → Type v} [∀ l, Fintype (τ l)] {k : ιA → ℕ}, (∀ l, 2 ≤ k l) →
  ∀ {RA : ιA → ℕ → ℕ → Prop} {N : ∀ l, DFA (ℕ × ℕ) (τ l)},
    (∀ l, RelRecognizedBy (k l) (RA l) (N l)) → (∀ l y x, RA l y x → R y x) →
  ∀ (ap : ιP → ℕ), (∀ j, 1 ≤ ap j) →
  ∀ (Hc : ιC → ℕ → ℕ → Prop), (∀ i, PairCellIf D0 (fun _ => True) (Hc i)) →
  ∀ (He : ιE → ℕ → ℕ → Prop), (∀ i, ExCell (He i)) →
  ∀ (Wc : ιW → ℕ → ℕ → Prop) (Wd : ιW → ℕ), (∀ i, GeomWidthLe D0 (Wd i) (Wc i)) →
  ∀ (lam : ℝ), 0 < lam →
  ∀ (Rs : ιS → ℕ → ℕ → Prop) (bs : ιS → ℝ), (∀ j, 0 ≤ bs j) →
    (∀ j y x, Rs j y x → FD D0 y x → ∃ m : ℕ, |(y : ℝ) - lam * (2 : ℝ) ^ m| ≤ bs j * (x + 1)) →
  ∀ X0 : Finset ℕ,
    ¬ ∀ y x, R y x → FD D0 y x →
        (∃ l, G l y x) ∨ (∃ l, RA l y x) ∨ (∃ j, ∃ m : ℕ, y = ap j * 2 ^ m) ∨
        (∃ i, Hc i y x) ∨ (∃ i, He i y x) ∨ (∃ i, Wc i y x) ∨ (∃ j, Rs j y x) ∨ x ∈ X0

end Collatz.Buchi.R3.F28a
