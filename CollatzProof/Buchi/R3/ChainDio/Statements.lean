import CollatzProof.Buchi.R3.TransCh.Statements

/-!
# Statements of the mirror of direction 1: `ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`

Written proof: the mirror case in the written proof (the setting, the three lemmas, the correspondence table,
and the hypotheses). Only the statements and the definitions they need; no proofs here.

Minor points on the statements are noted in the docstrings below.

Mirror: cells where the chain point $y$ is near a power of 3, $a3^n$ (in the original case $y$ is near $a2^m$).
The hypotheses are of the same type as in `R3/F28a`: `≺` is transitive and well-founded and descends at every step (`T n ≺ n` for `n > 2`, no waiting).
It is not assumed that the cells are contained in `≺`. The only external input is Matveev (2000) Cor. 2.3 (`TransCh.MatveevCor23Hyp`).
The conclusions of the three lemmas do not involve `≺` (the chain `y` is determined by `T` alone), so `≺` appears only in the corollary `transChMirror_stmt`.

$\mathcal K$ is written as a subset of $\{1 \le k \le t\}$ (`Finset.Icc 1 t`).
Matveev's degree $D$, $\kappa$ and $\alpha_j$ appear only inside `TransCh.MatveevCor23Hyp`; they are different quantities from the $D$
of the main text (the chain factor) and $\alpha, \beta$ (the coefficients of the cells). $\Omega = A_1A_2$.
$D$ is a natural number (`D : ℕ`). The written proof setting does not state the type of $D \ge 8$; as upstream (`R3/Y2U`), we read $D \in \mathbb N$
(a real $D$ is outside the statements).
**What non-vacuity depends on**: `chainDioInhP_stmt`, `chain3TP_stmt`, `chain23P_stmt`, `transChMirror_stmt` all
have the form `MatveevCor23Hyp → …`, so their non-vacuity depends on the transcription `MatveevCor23Hyp` following from the source
(checked against the source). If the transcription were stronger than the source (false), the four would be vacuously true.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.ChainDio

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

/-! ## Quantities -/

/-- $g'(t; a, c') := \log_D(12ac'\ln2) + \kappa_0\log_D\bigl(2e(2 + t\log_3(2D))\bigr)$. -/
noncomputable def gP (D t : ℕ) (a c' : ℝ) : ℝ :=
  Real.logb D (12 * a * c' * Real.log 2) +
    kappa0 * Real.logb D (2 * Real.exp 1 * (2 + (t : ℝ) * Real.logb 3 (2 * D)))

/-- $\Delta := \lceil\sqrt t\,\rceil$. -/
noncomputable def Delta (t : ℕ) : ℕ := ⌈Real.sqrt t⌉₊

/-- The rate $\varphi'(t) := \max(0, K'_\Delta) + 3(1 + \max(0, g'(t; a, c + \mu M'_\Delta)))
+ 2A'^*_\Delta(1 + \max(0, g'(t; a, c))) + \lceil t/\Delta\rceil$. $\mu := \max(\lvert\alpha\rvert, \lvert\beta\rvert)$,
$M'_\Delta := c(6(2D)^\Delta + 1)$, $K'_\Delta := \lceil\log_D(2a(c + \mu M'_\Delta))\rceil$,
$A'^*_\Delta := \log_2(\mu(1 + 6(2D)^\Delta)) + 2 + \log_2(2 + \Delta\log_3(2D))$. $\lceil t/\Delta\rceil$ is `Nat.ceil`
($\Delta \ge 1$ for $t \ge 1$). -/
noncomputable def phi3T (D a : ℕ) (c : ℝ) (α β : ℤ) (t : ℕ) : ℝ :=
  let Δ : ℕ := Delta t
  let μ : ℝ := max |(α : ℝ)| |(β : ℝ)|
  let M : ℝ := c * (6 * (2 * (D : ℝ)) ^ Δ + 1)
  let K : ℤ := ⌈Real.logb D (2 * a * (c + μ * M))⌉
  let Astar : ℝ := Real.logb 2 (μ * (1 + 6 * (2 * (D : ℝ)) ^ Δ)) + 2 +
    Real.logb 2 (2 + (Δ : ℝ) * Real.logb 3 (2 * D))
  max 0 (K : ℝ) + 3 * (1 + max 0 (gP D t a (c + μ * M))) +
    2 * Astar * (1 + max 0 (gP D t a c)) + (⌈(t : ℝ) / (Δ : ℝ)⌉₊ : ℝ)

/-- $\eta_\beta := \inf_{u \ge 1}\lvert 1 - \beta3^{-u}\rvert$ (an infimum, not a minimum:
for $\beta < 0$ the infimum 1 is not attained). `u + 1` makes $u$ range over $u \ge 1$. The real `iInf` is the infimum of a family bounded
below ($\ge 0$), the same as $\eta_\beta$ in the written proof. -/
noncomputable def etaBeta (β : ℤ) : ℝ := ⨅ u : ℕ, |1 - (β : ℝ) / (3 : ℝ) ^ (u + 1)|

/-- $C_\beta := (4 + \lvert\beta\rvert)/\eta_\beta$. -/
noncomputable def CBeta (β : ℤ) : ℝ := (4 + |(β : ℝ)|) / etaBeta β

/-- The rate $\varphi''(t) := \max(0, K''_\Delta) + 2(1 + \max(0, g'(t; a, c + \lvert\beta\rvert M''_\Delta)))
+ \lceil t/\Delta\rceil + \lfloor U''^*_\Delta\rfloor^+(1 + \max(0, g'(t; a3^{\lfloor U''^*_\Delta\rfloor^+}, c)))$.
$M''_\Delta := c(6C_\beta(2D)^\Delta + 1)$,
$K''_\Delta := \lceil\log_D(2a(c + \lvert\beta\rvert M''_\Delta)(1 + 2/\eta_\beta))\rceil$,
$U''^*_\Delta := 1 + \log_3(\log_2(6C_\beta) + \Delta\log_2(2D))$, $\lfloor\cdot\rfloor^+ := \max(0, \lfloor\cdot\rfloor)$
(`Int.toNat ⌊·⌋`). -/
noncomputable def phi23 (D a : ℕ) (c : ℝ) (β : ℤ) (t : ℕ) : ℝ :=
  let Δ : ℕ := Delta t
  let η : ℝ := etaBeta β
  let M : ℝ := c * (6 * CBeta β * (2 * (D : ℝ)) ^ Δ + 1)
  let K : ℤ := ⌈Real.logb D (2 * a * (c + |(β : ℝ)| * M) * (1 + 2 / η))⌉
  let U : ℝ := 1 + Real.logb 3 (Real.logb 2 (6 * CBeta β) + (Δ : ℝ) * Real.logb 2 (2 * D))
  let Up : ℕ := (⌊U⌋).toNat
  max 0 (K : ℝ) + 2 * (1 + max 0 (gP D t a (c + |(β : ℝ)| * M))) + (⌈(t : ℝ) / (Δ : ℝ)⌉₊ : ℝ) +
    (Up : ℝ) * (1 + max 0 (gP D t ((a : ℝ) * (3 : ℝ) ^ Up) c))

/-! ## Conditions on the cells -/

/-- The condition of the type of Lemma `ChainDio.chainDioInhP` (cell form: the hypothesis of the lemma written for each pair in $H \cap F_D$):
for every $(y, x) \in H \cap F_D$ there are integers $n, L \ge 0$ with $\lvert y - a3^n\rvert \le b(x+1)$ and
$\lvert 3^n - \gamma2^L\rvert \le c'x$. -/
def CondDIOp (D a : ℕ) (b γ c' : ℝ) (H : ℕ → ℕ → Prop) : Prop :=
  ∀ y x, H y x → FD D y x → ∃ n L : ℕ,
    |(y : ℝ) - a * (3 : ℝ) ^ n| ≤ b * (x + 1) ∧ |(3 : ℝ) ^ n - γ * (2 : ℝ) ^ L| ≤ c' * x

/-- The condition (P3′) (the numerical conditions $D \ge 8$, $a \ge 1$, $0 \le b \le D/2$, $c > 0$, $\alpha, \beta$ nonzero odd, are
hypotheses of the lemma statement): for every $(y, x) \in H \cap F_D$ there are integers $n, m, m' \ge 0$ with
$\lvert y - a3^n\rvert \le b(x+1)$ and $\lvert 3^n - \alpha2^m - \beta2^{m'}\rvert \le cx$. -/
def CondP3p (D a : ℕ) (b c : ℝ) (α β : ℤ) (H : ℕ → ℕ → Prop) : Prop :=
  ∀ y x, H y x → FD D y x → ∃ n m m' : ℕ,
    |(y : ℝ) - a * (3 : ℝ) ^ n| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n - α * (2 : ℝ) ^ m - β * (2 : ℝ) ^ m'| ≤ c * x

/-- The condition (P23′) (the numerical conditions $D \ge 8$, $a \ge 1$, $0 \le b \le D/2$, $c > 0$, $\alpha \ne 0$, $3 \nmid \beta$, are
hypotheses of the lemma statement): for every $(y, x) \in H \cap F_D$ there are integers $n, n', m \ge 0$ with
$\lvert y - a3^n\rvert \le b(x+1)$, $\lvert 3^n - \beta3^{n'} - \alpha2^m\rvert \le cx$, and
"$n' < n$" or "$n' = n$ and $\beta \ne 1$". -/
def CondP23p (D a : ℕ) (b c : ℝ) (α β : ℤ) (H : ℕ → ℕ → Prop) : Prop :=
  ∀ y x, H y x → FD D y x → ∃ n n' m : ℕ,
    |(y : ℝ) - a * (3 : ℝ) ^ n| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n - β * (3 : ℝ) ^ n' - α * (2 : ℝ) ^ m| ≤ c * x ∧
      (n' < n ∨ (n' = n ∧ β ≠ 1))

/-! ## Lemma `ChainDio.chainDioInhP` -/

/-- **Lemma `ChainDio.chainDioInhP`**.
Statement in the written proof: "$D \ge 8$, integer $a \ge 1$, $0 \le b \le D/2$, reals $\gamma > 0$, $c' > 0$. Take $x \ge 0$, $t \ge 1$ such that
$y_1, \dots, y_t$ are defined. Suppose that for each $k$ in $\mathcal K \subseteq [1, t]$ there are integers $n_k \ge 0$, $L_k \ge 0$ with
$\lvert y_k - a3^{n_k}\rvert \le b(x+1)$ and $\lvert 3^{n_k} - \gamma2^{L_k}\rvert \le c'x$. Then every element of $\mathcal K$ except the largest
is less than $g'(t; a, c')$. In particular $\#\mathcal K \le 1 + \max(0, g'(t; a, c'))$."
(The monotonicity "$g'$ is increasing in $a$, $c'$, $t$" is `gP_mono_stmt`.)
All hypotheses: as above, and Matveev's Cor. 2.3 (used with $n = 2$, $(\alpha_1, \alpha_2) = (3, 2)$, $B = 2\varsigma$; in
`TransCh.matveev23_stmt`, $u = -p$, $v = \varsigma$, $B = 2\varsigma$). `≺` does not appear. The written proof's "every element except
the largest is less than $g'$" is written as "every `k` for which some `k' ∈ 𝒦` has `k < k'` is less than $g'$" (equivalent). -/
def chainDioInhP_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ (D a : ℕ) (b γ c' : ℝ), 8 ≤ D → 1 ≤ a → 0 ≤ b → b ≤ (D : ℝ) / 2 → 0 < γ → 0 < c' →
  ∀ (x t : ℕ) (y : ℕ → ℕ), 1 ≤ t → IsChain D x t y →
  ∀ (Ks : Finset ℕ) (n L : ℕ → ℕ), Ks ⊆ Finset.Icc 1 t →
    (∀ k ∈ Ks, |(y k : ℝ) - a * (3 : ℝ) ^ n k| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n k - γ * (2 : ℝ) ^ L k| ≤ c' * x) →
    (∀ k ∈ Ks, ∀ k' ∈ Ks, k < k' → (k : ℝ) < gP D t a c') ∧
      (Ks.card : ℝ) ≤ 1 + max 0 (gP D t a c')

/-- The end of the lemma: "$g'$ is increasing in $a$, $c'$, $t$" (in the range $a, c' > 0$, $D \ge 8$). -/
def gP_mono_stmt : Prop :=
  ∀ (D : ℕ), 8 ≤ D → ∀ (t t' : ℕ) (a a' c c' : ℝ), t ≤ t' → 0 < a → a ≤ a' → 0 < c → c ≤ c' →
    gP D t a c ≤ gP D t' a' c'

/-- The cell form of Lemma `ChainDio.chainDioInhP` (the "in particular" of the lemma; the mirror of the "in particular, $H$ is $D$-chain-sparse with rate
$1 + g_a$" of Lemma `F28a.chainDio_stmt`. Not stated explicitly with the lemma, but it follows from the counting bound of the lemma and $g'(t) = O(\kappa_0\log t)$):
an $H$ satisfying `CondDIOp` is $D$-chain-sparse with rate $1 + \max(0, g'(t; a, c'))$. -/
def chainDioInhP_cell_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ (D a : ℕ) (b γ c' : ℝ), 8 ≤ D → 1 ≤ a → 0 ≤ b → b ≤ (D : ℝ) / 2 → 0 < γ → 0 < c' →
  ∀ H : ℕ → ℕ → Prop, CondDIOp D a b γ c' H →
    ChainSparse D (fun t => 1 + max 0 (gP D t a c')) H

/-! ## Lemmas `ChainDio.chain3TP` and `ChainDio.chain23P` -/

/-- **Lemma `ChainDio.chain3TP`**. Statement in the written proof:
"An $H$ satisfying (P3′) is $D$-chain-sparse with rate $\varphi'$." ((P3′): $D \ge 8$, integer $a \ge 1$, $0 \le b \le D/2$, real $c > 0$,
nonzero odd $\alpha, \beta$, $\mu := \max(\lvert\alpha\rvert, \lvert\beta\rvert)$, and for every $(y, x) \in H \cap F_D$ there are integers
$n, m, m' \ge 0$ with $\lvert y - a3^n\rvert \le b(x+1)$ and $\lvert 3^n - \alpha2^m - \beta2^{m'}\rvert \le cx$.)
The rate is `phi3T D a c α β` ($\varphi'(t) = O(\kappa_0\sqrt t\log t)$; $\varphi'(t)/t \to 0$ is part of `ChainSparse`).
All hypotheses: as above, and Matveev's Cor. 2.3 (through Lemma `ChainDio.chainDioInhP`). `≺` does not appear.
(Minor point: the $L_k$ of step 4 of the written proof clashes in notation with $L_k = \max(m_k, m'_k)$ of step 0. What step 4 passes to `ChainDio.chainDioInhP` is
$\ell_k$. This does not affect the statement.) -/
def chain3TP_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ (D a : ℕ) (b c : ℝ) (α β : ℤ), 8 ≤ D → 1 ≤ a → 0 ≤ b → b ≤ (D : ℝ) / 2 → 0 < c →
    Odd α → Odd β →
  ∀ H : ℕ → ℕ → Prop, CondP3p D a b c α β H → ChainSparse D (phi3T D a c α β) H

/-- **Lemma `ChainDio.chain23P`**. Statement in the written proof:
"An $H$ satisfying (P23′) is $D$-chain-sparse with rate $\varphi''$." ((P23′): $D \ge 8$, integer $a \ge 1$, $0 \le b \le D/2$, real $c > 0$,
nonzero integer $\alpha$, integer $\beta$ not divisible by 3, and for every $(y, x) \in H \cap F_D$ there are integers $n, n', m \ge 0$ with
$\lvert y - a3^n\rvert \le b(x+1)$, $\lvert 3^n - \beta3^{n'} - \alpha2^m\rvert \le cx$, and "$n' < n$" or "$n' = n$ and $\beta \ne 1$".)
The rate is `phi23 D a c β` ($\eta_\beta$ is the infimum `etaBeta`; the corrected form).
All hypotheses: as above, and Matveev's Cor. 2.3. `≺` does not appear. -/
def chain23P_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ (D a : ℕ) (b c : ℝ) (α β : ℤ), 8 ≤ D → 1 ≤ a → 0 ≤ b → b ≤ (D : ℝ) / 2 → 0 < c →
    α ≠ 0 → ¬ (3 : ℤ) ∣ β →
  ∀ H : ℕ → ℕ → Prop, CondP23p D a b c α β H → ChainSparse D (phi23 D a c β) H

/-! ## Corollary: adding the mirror cells to `TransCh.transCh` does not break the barrier -/

/-- Mirror cell: a relation satisfying one of `CondDIOp`, (P3′), (P23′) together with its numerical conditions
(the constants are fixed with respect to $D$; $b \le D/2$ with the same $D$). -/
def MirrorCell (D : ℕ) (H : ℕ → ℕ → Prop) : Prop :=
  (∃ (a : ℕ) (b γ c' : ℝ), 1 ≤ a ∧ 0 ≤ b ∧ b ≤ (D : ℝ) / 2 ∧ 0 < γ ∧ 0 < c' ∧
      CondDIOp D a b γ c' H) ∨
  (∃ (a : ℕ) (b c : ℝ) (α β : ℤ), 1 ≤ a ∧ 0 ≤ b ∧ b ≤ (D : ℝ) / 2 ∧ 0 < c ∧
      Odd α ∧ Odd β ∧ CondP3p D a b c α β H) ∨
  (∃ (a : ℕ) (b c : ℝ) (α β : ℤ), 1 ≤ a ∧ 0 ≤ b ∧ b ≤ (D : ℝ) / 2 ∧ 0 < c ∧
      α ≠ 0 ∧ ¬ (3 : ℤ) ∣ β ∧ CondP23p D a b c α β H)

/-- **Corollary `ChainDio.transChMirror_stmt`** (the composition of the three lemmas with Theorem `TransCh.transCh`,
the mirror of Corollary `F28a.transChEx_stmt`; the proof is one line from the three lemmas and `TransCh.transCh`). Statement:
"Let $\prec$ be transitive and well-founded, descending at every step. There is no $D \ge 8$ with
$\prec \cap F_D \subseteq \bigcup G_l \cup \bigcup H_i \cup \bigcup M_j \cup (S \times \mathbb N) \cup (\mathbb N \times X_0)$
($G_l$ good, $H_i$ $D$-chain-sparse, $M_j$ mirror cells, $S$ self-avoiding, $X_0$ finite)."
All hypotheses: `≺` is transitive and well-founded and descends at every step (no waiting); Matveev's Cor. 2.3. It is not assumed that the cells, `G`, `H` are
contained in `≺`. All index types are finite (possibly empty). -/
def transChMirror_stmt : Prop :=
  MatveevCor23Hyp →
  ∀ {R : ℕ → ℕ → Prop}, Y2U.Barrier R →
  ∀ D : ℕ, 8 ≤ D →
  ∀ {ιG ιH ιM : Type} [Fintype ιG] [Fintype ιH] [Fintype ιM]
    (G : ιG → ℕ → ℕ → Prop) (E K : ιG → ℕ), (∀ l, Good R (E l) (K l) (G l)) →
  ∀ (H : ιH → ℕ → ℕ → Prop) (φ : ιH → ℕ → ℝ), (∀ i, ChainSparse D (φ i) (H i)) →
  ∀ (Mc : ιM → ℕ → ℕ → Prop), (∀ j, MirrorCell D (Mc j)) →
  ∀ (S : ℕ → Prop), SelfAvoid D S →
  ∀ X0 : Finset ℕ,
    ¬ ∀ y x, R y x → FD D y x →
        (∃ l, G l y x) ∨ (∃ i, H i y x) ∨ (∃ j, Mc j y x) ∨ S y ∨ x ∈ X0

end Collatz.Buchi.R3.ChainDio
