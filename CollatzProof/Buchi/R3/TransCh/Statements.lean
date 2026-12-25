import CollatzProof.Buchi.R3.Y2U.Statements
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Statements of the base (definitions and Theorem `TransCh.transCh`) and the hypothesis of Matveev's Corollary 2.3

Written proof: the setting and notation, self-avoidance,
and the definition of chain-sparseness with Theorem `TransCh.transCh`.

No proofs here (only the statements and the definitions they need).

Notation: `R y x` means `y ≺ x`. `T` is `Collatz.Buchi.T` (`LemmaB.lean`, `T 0 = 0`).
The first long point, `Exc` and the barrier hypothesis are `Y2U.FirstLong`, `Y2U.Exc`, `Y2U.Barrier` of the statements in `R3/Y2U/Statements.lean`,
used as they are (not redefined).

External input: Matveev (2000), Corollary 2.3, stated explicitly as the hypothesis `MatveevCor23Hyp`.
The statement is written close to the original form (`n` numbers, the degree of the number field, heights, the constant `C₁(n, κ)`), and
the form used here, `matveev23_stmt`, with `n = 2`, `ℚ`, `(α₁, α₂) = (2, 3)`, is derived from it in Lean.

-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.TransCh

open Collatz.Buchi

/-! ## Definitions -/

/-- $F_D := \{(y, x) \mid y \ge D(x+1)\}$ of the paper. -/
def FD (D y x : ℕ) : Prop := D * (x + 1) ≤ y

/-- The "sequence of first long points" of the written proof: `y 0 = x`, and for `k < t`, `y (k+1)` is the first `D`-long point of `y k`
(`Y2U.FirstLong`; $y_{k+1} = T^{j_0(y_k)}(y_k)$, where $j_0$ is the least $j$ with $T^j(y_k) \ge D(y_k+1)$).
The written proof's "$y_1, \dots, y_t$ are defined" is "there is `y` with `IsChain D x t y`". `FirstLong` determines the next point
uniquely ($j_0$ is least), so this `y` is unique on `0..t`, determined by `T` alone and independent of `≺`.
The values of `y` beyond `t` do not matter. -/
def IsChain (D x t : ℕ) (y : ℕ → ℕ) : Prop :=
  y 0 = x ∧ ∀ k, k < t → Y2U.FirstLong D (y (k + 1)) (y k)

/-- The "$(E, K)$-good relation" of the written proof (with respect to `≺`): for all $C, x$, if "$\mathrm{Exc}_C(z)$ for every $z$ in $\downarrow x$",
then $T^n(y) \le E(y+1) + K$ for every $(y, x) \in G$ and every $n$.
$\downarrow x := \{z \mid z \prec x\}$. $K$ does not depend on $C$.
Difference from the written proof (equivalent): the written proof requires $E \ge 1$ and does not state the types of $E, K, C$. Here `E K C : ℕ`, and
$E \ge 1$ is not part of the definition. If a relation is $(E, K)$-good, it is $(\max(1, \lceil E\rceil_+), \lceil K\rceil_+)$-good
(ceilings from real $E, K$ to natural numbers; negative $K$ becomes 0); $\mathrm{Exc}_C$ implies $\mathrm{Exc}_{\lceil C\rceil}$;
and good with `E = 0` implies good with `E = 1`; so under every reading the meaning of "there is a good relation" is unchanged. -/
def Good (R : ℕ → ℕ → Prop) (E K : ℕ) (G : ℕ → ℕ → Prop) : Prop :=
  ∀ C x : ℕ, (∀ z, R z x → Y2U.Exc C z) → ∀ y, G y x → ∀ n, T^[n] y ≤ E * (y + 1) + K

/-- The written proof's definition "$H$ is $D$-chain-sparse with rate $\varphi$": $\varphi \colon \mathbb N \to [0, \infty)$ with
$\varphi(t)/t \to 0$, and for every $x \ge 0$ and every $t \ge 1$ for which $y_1(x), \dots, y_t(x)$ are defined,
$\#\{k \in [1, t] \mid (y_k(x), x) \in H\} \le \varphi(t)$.
Formulation (equivalent): the count condition is written as "for every subset `s` of `[1, t]` such that `(y k, x) ∈ H` for every `k` in `s`,
`#s ≤ φ t`" (taking `s` to be $\{k \in [1,t] \mid (y_k, x) \in H\}$ gives the written proof's form; conversely, such `s` are subsets of it).
This keeps `Decidable` instances out of the statement. For $t = 0$, $\varphi(0)/0$ is `φ 0 / 0 = 0` in Lean, which does not affect the limit. -/
def ChainSparse (D : ℕ) (φ : ℕ → ℝ) (H : ℕ → ℕ → Prop) : Prop :=
  (∀ t, 0 ≤ φ t) ∧ Filter.Tendsto (fun t : ℕ => φ t / (t : ℝ)) Filter.atTop (nhds 0) ∧
    ∀ (x t : ℕ) (y : ℕ → ℕ), 1 ≤ t → IsChain D x t y →
      ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 t → (∀ k ∈ s, H (y k) x) → (s.card : ℝ) ≤ φ t

/-- "Self-avoiding" in the sense of the paper (the definition used in `TransCh.transCh`): if the first long point of $y \in S$ is defined,
it does not lie in $S$. -/
def SelfAvoid (D : ℕ) (S : ℕ → Prop) : Prop :=
  ∀ y y', S y → Y2U.FirstLong D y' y → ¬ S y'

/-! ## Theorem `TransCh.transCh` -/

/-- **Theorem `TransCh.transCh`**. The written proof's statement:
"Let $\prec$ be a transitive, well-founded relation on $\mathbb N$ with $T(n) \prec n$ for every $n > 2$. Then for no $D \ge 8$ do we have
$\prec \cap F_D \subseteq G_1 \cup \cdots \cup G_r \cup H_1 \cup \cdots \cup H_s \cup F_{\mathrm{sa}} \cup (\mathbb N \times X_0)$,
where $G_l$ is an $(E_l, K_l)$-good relation, $H_i$ is $D$-chain-sparse with rate $\varphi_i$,
$F_{\mathrm{sa}} \subseteq S \times \mathbb N$ with $S$ self-avoiding, and $X_0$ is a finite set. It is not assumed that $G_l$, $H_i$, $F_{\mathrm{sa}}$
are contained in $\prec$."
$D$ is a natural number (`D : ℕ`). The written proof does not state the type of $D \ge 8$; as upstream (`R3/Y2U`),
we read $D \in \mathbb N$ (real $D$ is outside the statement; the written proof's argument is the same for real $D$).
All the hypotheses: `≺` is transitive, well-founded and descends at every step (`T n ≺ n` for `n > 2`, no waiting). Automaticity of `≺` is not assumed.
$D \ge 8$. $r, s \ge 0$ (the index types `ιG`, `ιH` are finite and may be empty). No base appears (automatic relations
enter as good relations through Lemma `F28a.gAut_stmt`, in `R3/F28a`).
Difference from the written proof (stronger, equivalent): the term $F_{\mathrm{sa}} \subseteq S \times \mathbb N$ is replaced by $S \times \mathbb N$ itself (`S y`).
The union of the cover becomes larger, so the cover hypothesis is weaker, and the conclusion "there is no cover" is stronger than the written proof. The written proof's form
follows at once from $F_{\mathrm{sa}} \subseteq S \times \mathbb N$. -/
def transCh_stmt : Prop :=
  ∀ {R : ℕ → ℕ → Prop}, Y2U.Barrier R →
  ∀ D : ℕ, 8 ≤ D →
  ∀ {ιG ιH : Type} [Fintype ιG] [Fintype ιH]
    (G : ιG → ℕ → ℕ → Prop) (E K : ιG → ℕ), (∀ l, Good R (E l) (K l) (G l)) →
  ∀ (H : ιH → ℕ → ℕ → Prop) (φ : ιH → ℕ → ℝ), (∀ i, ChainSparse D (φ i) (H i)) →
  ∀ (S : ℕ → Prop), SelfAvoid D S →
  ∀ X0 : Finset ℕ,
    ¬ ∀ y x, R y x → FD D y x →
        (∃ l, G l y x) ∨ (∃ i, H i y x) ∨ S y ∨ x ∈ X0

/-! ## Matveev (2000), Corollary 2.3 (a hypothesis) -/

/-- Matveev's (2000) constant $C_1(n, \kappa) = \min\{\kappa^{-1}(\tfrac12 en)^\kappa 30^{n+3}n^{3.5},\ 2^{6n+20}\}$
(as transcribed). For $n = 2$, $\kappa = 1$ it is $7.4732\times10^8$ (this value does not enter the statement). -/
noncomputable def matveevC1 (n : ℕ) (κ : ℝ) : ℝ :=
  min (κ⁻¹ * (Real.exp 1 * (n : ℝ) / 2) ^ κ * (30 : ℝ) ^ (n + 3) * (n : ℝ) ^ (3.5 : ℝ))
    ((2 : ℝ) ^ (6 * n + 20))

/-- **Hypothesis: the real case ($\kappa = 1$) of Matveev (2000), Corollary 2.3** (E. M. Matveev, An explicit lower bound for a homogeneous
rational linear form in the logarithms of algebraic numbers. II, Izv. Math. 64:6 (2000), 1217–1269, Corollary 2.3. Page 1219 of the original (the
beginning of §2, (2.4), Corollary 2.3), (1.3) and (1.4) on p. 1218, and pp. 1225–1226 (§5, heights) were checked against page images. It is stated
explicitly as a hypothesis; it is not proved). Original (p. 1219): at the beginning of §2, "$\mathbb K$ is an algebraic number field of degree
$D$ over $\mathbb Q$ embedded in $\mathbb C$, $\kappa = 1$ if $\mathbb K \subseteq \mathbb R$, $\alpha_1, \dots, \alpha_n \in \mathbb K^\ast$,
and $\ln\alpha_1, \dots, \ln\alpha_n$ are arbitrary fixed nonzero values of the logarithms". Corollary 2.3:
if $\Lambda \ne 0$, $A_j \ge \max\{Dh(\alpha_j), \lvert\ln\alpha_j\rvert, 0.16\}$ (2.4), $B$ is as in (1.3) (it may be replaced by $B^\ast$ (1.4)),
and $\Omega = A_1\cdots A_n$, then $\ln\lvert\Lambda\rvert > -C_1(n)D^2\Omega\ln(eD)\ln(eB)$, with
$C_1(n, \kappa) = \min\{\kappa^{-1}(en/2)^\kappa 30^{n+3}n^{3.5}, 2^{6n+20}\}$. Corollary 2.3 has no hypothesis of linear independence or $b_n \ne 0$.
Correspondence with the Lean quantities:
* A number field `K` (degree $D$ = `Module.finrank ℚ K`) and a real embedding `σ : K →+* ℝ` ($\mathbb K := \sigma(K) \subseteq \mathbb R$, $\kappa = 1$).
* A finite index `ι` ($n$ = `Fintype.card ι`) and the index `jn` of the denominator in (1.3) (the original's $A_n$; the original lists the indices as
  $1, \dots, n$ with $A_n$ last; Corollary 2.3 assumes no ordering, so reordering `jn` to the end gives the original form).
* $\alpha_j$ = `α j`, $\sigma(\alpha_j) > 0$, $\ln\alpha_j$ = `Real.log (σ (α j))` (the real logarithm, one of the original's "arbitrary fixed values
  of the logarithm"). The original fixes the values of the logarithms to be **nonzero**, so $\sigma(\alpha_j) = 1$, where the real logarithm is 0,
  is excluded by `σ (α j) ≠ 1` (equivalent to `Real.log (σ (α j)) ≠ 0` under `0 < σ (α j)`). Without this line the hypothesis would be wider than the
  original (it would allow $\alpha_j = 1$ with real logarithm 0). That wider form follows from this one and Lemma 6.1 (Liouville's inequality) on p.
  1230 of the original (drop the terms with $\sigma(\alpha_j) = 1$), but this line is included to match the wording.
* $Dh(\alpha_j)$ = `Height.logHeight₁ (α j)` (Mathlib's height on number fields: the sum over the infinite places
  with weights `mult` and over the finite places with normalized absolute values, equal to $[K:\mathbb Q]h(\alpha_j)$: the infinite places are counted `mult` times
  and the finite places are summed over the family normalized by `adicAbv` (base $N\mathfrak p$) (`NumberField.logHeight₁_eq`), so it is $[K:\mathbb Q]h$. No Mathlib
  lemma states this equality for general $K$. For the $K = \mathbb Q$ that is used, it is direct by `Rat.logHeight₁_natCast`). §5 of the original (pp. 1225–1226) gives
  $D\,h(\alpha) = \sum_\sigma\max\{0, \ln\lvert\alpha\rvert_\sigma\}$ (counting the $D$ embeddings with complex conjugate pairs counted twice, and for finite places
  $\lvert\alpha\rvert_\sigma = (\mathrm{Norm}\,\mathfrak p)^{-\mathrm{ord}_{\mathfrak p}\alpha}$), which agrees term by term with the right-hand side of `logHeight₁_eq`.
* $b_j$ = `b j` (integers), $\Lambda = \sum_j b_j\ln\alpha_j$.
* (1.3): $B = \max\{1, \max_j\lvert b_j\rvert A_j/A_n\}$. Here it is written as "any real `B` at least this value". The coefficient
  $C_1D^2\Omega\ln(eD)$ on the right is positive ($A_j \ge 0.16$), and the right-hand side is decreasing in $B$, so this is equivalent to the original.
Points to check (for an independent check; not explicit in the transcription):
(a) Whether the original's $D$ is the degree of a number field containing the $\alpha_j$ or the degree of $\mathbb Q(\alpha_1, \dots, \alpha_n)$ (this statement,
written with the larger field, follows from the original under either reading: if $D' \mid D$ then $A_j \ge Dh \ge D'h$, and the right-hand side is decreasing in $D$).
(b) The wording of the condition for $\kappa = 1$ ("$\mathbb K \subset \mathbb R$"?). (c) Whether the $b_j$ in (1.3) carry absolute values (under the reading without
them, the original's $B$ is smaller, and this statement follows from it). (d) The normalization of heights ($h(\alpha) = \ln\lvert\alpha\rvert$ for $\alpha \in \mathbb Z$,
$\alpha \ne 0$: p. 1226 of the original) and its agreement with Mathlib's `logHeight₁` (if `logHeight₁` were smaller than $Dh$, this statement would be stronger
than the original, so this needs checking). (e) The form of $n^{3.5}$ and $(en/2)^\kappa$ in the constant. (f) The reading that $A_j$ may be any reals satisfying
(2.4) and the $B$ of (1.3) is determined by those $A_j$ (taking $A_n$ large makes $B$ small). Whether an ordering condition is present does not affect the strength:
even under a reading where the original requires an ordering such as $A_n = \max_j A_j$, this statement follows by replacing `jn` with an index of maximal $A$
($A_{j^\ast} \ge A_{j_n}$ makes the value of (1.3) smaller; checked in separate Lean code).
(g) The range of $n$. It has not been checked whether the original allows $n \ge 1$, so to be safe $n \ge 2$ (`2 ≤ Fintype.card ι`) is included as a hypothesis
(on the weakening side; only $n = 2$ is used here).
An independent check: under every reading (a)–(g), this statement is not stronger than the original within the transcribed material ((c) and (f) proved in
separate Lean code, and (d): `logHeight₁` equals $Dh$, so nothing is strengthened). `matveev23_stmt` follows from this transcription.
Check against the primary source: (a) $D$ is the degree of the field $\mathbb K$ containing the $\alpha_j$. (b) "$\kappa = 1$ if $\mathbb K \subseteq \mathbb R$".
(c) (1.3) has $\lvert b_j\rvert$. (d) They agree, as above. (e) The $\min$ of $\tfrac1\kappa(\tfrac12en)^\kappa30^{n+3}n^{3.5}$ and $2^{6n+20}$.
(f) Corollary 2.3 requires only "$A_j$ as in (2.4), $B$ as in (1.3)" and no ordering (the proof on p. 1266 also says "changing the order of summation if necessary").
(g) There is no explicit lower bound for $n$ on p. 1219, but the proof of Corollary 2.3 (p. 1266) checks (21.7) for $n \ge 2$, so $n \ge 2$ is within its range.
Corollary 2.3 has no further hypotheses such as multiplicative independence. This was wider than the original only for zero logarithms, excluded by `σ (α j) ≠ 1` above. -/
def MatveevCor23Hyp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℝ)
    {ι : Type} [Fintype ι] (jn : ι) (α : ι → K) (b : ι → ℤ) (A : ι → ℝ),
    2 ≤ Fintype.card ι →
    (∀ j, 0 < σ (α j)) →
    (∀ j, σ (α j) ≠ 1) →
    (∀ j, Height.logHeight₁ (α j) ≤ A j ∧ |Real.log (σ (α j))| ≤ A j ∧ (0.16 : ℝ) ≤ A j) →
    (∑ j, (b j : ℝ) * Real.log (σ (α j))) ≠ 0 →
    ∀ B : ℝ, 1 ≤ B → (∀ j, |(b j : ℝ)| * A j / A jn ≤ B) →
      Real.log |∑ j, (b j : ℝ) * Real.log (σ (α j))| >
        -(matveevC1 (Fintype.card ι) 1 * ((Module.finrank ℚ K : ℕ) : ℝ) ^ 2 * (∏ j, A j) *
          Real.log (Real.exp 1 * ((Module.finrank ℚ K : ℕ) : ℝ)) * Real.log (Real.exp 1 * B))

/-- $\kappa_0 := C_1(2)\ln2\ln3$ of the paper (Lemma `F28a.gamma*_stmt`) ($C_1(2) = C_1(2, 1)$). -/
noncomputable def kappa0 : ℝ := matveevC1 2 1 * Real.log 2 * Real.log 3

/-- **The form used ($n = 2$, $\mathbb K = \mathbb Q$, $D = 1$, $(\alpha_1, \alpha_2) = (2, 3)$)**: derived from `MatveevCor23Hyp`
(the proof is in module `U_Mat23`). If $u \ln 2 + v \ln 3 \ne 0$ and $B \ge \max(1, \lvert u\rvert, \lvert v\rvert)$, then
$\ln\lvert u\ln2 + v\ln3\rvert > -\kappa_0\ln(eB)$, that is, $\lvert u\ln2 + v\ln3\rvert > (eB)^{-\kappa_0}$.
Derivation: `K = ℚ`, `σ = Rat.castHom ℝ`, `ι = Fin 2`, `jn = 1` (put $A_2 = \ln3 \ge A_1 = \ln2$ last), $A = (\ln2, \ln3)$. $\sigma(2) = 2 \ne 1$,
$\sigma(3) = 3 \ne 1$ (the logarithms are nonzero). The value of (1.3) is $\max(1, \lvert u\rvert\ln2/\ln3, \lvert v\rvert) \le B$.
$h(2) = \ln2$, $h(3) = \ln3$ by `Rat.logHeight₁_natCast`, and $D = 1$ by `Module.finrank_self`.
Where it is used: Lemma `F28a.gamma*_stmt` and `F28a.chainDio_stmt` of the paper ($\Lambda = d\ln2 - p\ln3$, $B = d$), and (iv) of Lemma `ChainDio.chainDioInhP`
($\Lambda = \varsigma\ln3 - p\ln2$, $1 \le \varsigma$, $2 \le p \le 2\varsigma$, $B = 2\varsigma$). -/
def matveev23_stmt : Prop :=
  MatveevCor23Hyp →
    ∀ u v : ℤ, (u : ℝ) * Real.log 2 + (v : ℝ) * Real.log 3 ≠ 0 →
      ∀ B : ℝ, 1 ≤ B → |(u : ℝ)| ≤ B → |(v : ℝ)| ≤ B →
        Real.log |(u : ℝ) * Real.log 2 + (v : ℝ) * Real.log 3| > -(kappa0 * Real.log (Real.exp 1 * B))

end Collatz.Buchi.R3.TransCh
