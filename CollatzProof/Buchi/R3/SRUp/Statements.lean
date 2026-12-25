import CollatzProof.Buchi.R3.LexMax.Statements
import CollatzProof.Buchi.R3.LexMax.AffPos

/-!
# Statements for the accompanying paper: `SRUp` and `SRUp.rho*_eq` (an upper bound on the per-step failure density $c^*(2,N)$)

(This file contains only definitions and `def <name>_stmt : Prop`, and no proofs.)

The statements follow the written proof of `SRUp.rho*_eq`, of the construction SR, and of the theorem `SRUp`,
with its corrections incorporated
(including the uniformity of $m_1$ in the third claim of the corollary and the separation of the numerical claims).
They build on the definitions of `R3/LexMax/Statements.lean` (LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`)
(`OClass`, `PadRecognizedBy`, `cStar`, `UDLeR`, `oddCnt`, `tailPr`, `mgf`, `rhoStar`, `InAffPos`, `cStarAffPos` are
not redefined).

Common assumptions (fixing the question of the written proof): the map is `Collatz.Buchi.T` (`T n = n/2` (even), `(3n+1)/2` (odd)). **Base 2 only**
(no claim is made for bases that are not powers of 2, or for bases $2^e$), **least-significant-digit alignment**, a complete deterministic machine that treats appending $(0,0)$ in the same way (`PadRecognizedBy`),
**transitive and well-founded** (hence irreflexive), failure at **every step** (no waiting): $E_\prec = \{n > 2 \mid \neg(T(n) \prec n)\}$ (`H4.EPrec`).
$c^*(2,N)$ is the infimum over the class $\mathcal O(2,N)$ of the **lower density** $\underline d(E_\prec)$ (`cStar`). Since the claims are on the upper-bound side,
bounding by $\bar d$ (`UDLeR`) is the stronger direction.

Correspondence:

* `SRUp.rho*_eq`: `rho_eq_stmt` ($\min_\lambda \mathrm{mgf} = \mathrm{mgf}(\lambda_0) = 2^{-c}$), `rhoStar_eq_stmt` (`rhoStar` of
  `R3/LexMax` is $2^{-c}$), `rho_logb4_stmt` ($\log(1/\rho)/\log 4 = c/2$). Corollary ("the exponent 0.025 is $c/2$"):
  `lexmax_cor_half_stmt` (the exponent of the LEXMAX corollary is exactly $c/2$), `cT_gt_stmt` ($0.025 < c/2$).
  **A different claim from `rho_half_stmt` of `R3/LexMax`**: that one gives the rational upper bounds $\mathrm{mgf}(1/2) < 0.96593$ and $\mathrm{mgf}(1/2)^{20} < 1/2$
  (a numerical part of LEXMAX that only borrows the name `SRUp.rho*_eq`), and states neither the identity $\rho = 2^{-c}$ nor $c/2$. `cT_gt_stmt` follows from it and from `rho_eq_stmt` ($2^{-c} \le \mathrm{mgf}(\lambda)$ for every $\lambda$).
* `SRUp.sr_order` (transitive, irreflexive, well-founded): `sr_order_stmt`. "Automatic in base 2 with least-significant-digit alignment" is `sr_machine_stmt` (below);
  membership in the class $\mathcal O$ altogether: `sr_inO_stmt`.
* `SRUp.sr_fail` (upper density of failure, and Chernoff): `sr_fail_stmt` ($\bar d(E_\prec) \le \Pr(S_{m+1} + \delta(m+1) > 0)$),
  `sr_tail_stmt` ($\le \rho_\delta^{m+1}$, also in the form for every $\lambda \ge 0$), `rho_delta_stmt` ($\rho_\delta \le \rho e^{\lambda_0\delta}$,
  giving $\rho_\delta < 1$).
* `SRUp.sr_machine` (number of states): `sr_machine_stmt` (the fine form of the upper bound), `sr_bound_le_stmt` (the coarse form $m(m+1)^32^m + V^2(2H+2)$),
  `sr_H_le_stmt` ($H \le D(1.5e^\delta)^m + 1$).
* `SRUp.sr_cor*` (corollary): first `sr_cor1_stmt`, second `sr_cor2_stmt` ($\limsup\log c^*(2,N)/\log N \le -c$), third `sr_cor3_stmt`
  ($c^*(2,N) \le CN^{-c}(\log N)^{4c}$). **Uniformity of $m_1$** ($m_1 = 11$ does not depend on $\delta$): `sr_m1_stmt`, and the
  explicit form using it, `sr_cor3_explicit_stmt` ($N \ge \widehat N_{11} = 77{,}856{,}768$, $C = e^{2\lambda_0}2^c(2/\ln 2)^{4c} \approx 3.40$).
* The parenthetical remark of the written proof and its update of the open problems: `sr_inAff_stmt` (SR is in the class $\mathcal P^{\mathrm{aff}}$),
  `sr_aff_cor_stmt` ($c^*_{\mathrm{aff}}(2,N) \le N^{-c+o(1)}$).
* Numerical values (optional; the numerical claims of the written proof): `cT_num_stmt` ($0.050044 < c < 0.050045$), `lam0_num_stmt` ($0.48807 < \lambda_0 < 0.48808$),
  `srC_num_stmt` ($3.39 < C < 3.41$). Outside the claims of the proof.

**Changes of formulation from the written proof (before, after, reason)**:

* $S_j$ and $\psi$: before: $S_j(r) = a_j\log 3 - j\log 2$, $\psi(r) = \max_{0\le j\le m}(S_j(r) + \delta j)$. After: `srTerm δ r j`
  ($a_j$ via `oddCnt`) and `psiSR m δ r := (range (m+1)).sup' _ (srTerm δ r)`. Equivalent. $\psi$ is applied to the residue `x % 2^m`.
* $\alpha_r$, $\Phi$, $\prec$: as in the written proof (`alphaSR`, `PhiSR`, `srRel`, `Nat.ceil`, `x / 2^m`). The domain of the relation is `ℕ`
  (the machine also reads pairs containing 0; the same convention as in `R3/LexMax`; on the upper-bound side this is stronger than the written proof).
* Parameter assumptions: before (written proof): $m \ge 1$, $\delta \in (0, \tfrac12\log\tfrac43)$, and an integer $D \ge 1/\delta$ are premises of the construction. After: each claim carries
  only the assumptions it uses. `sr_order_stmt` has no assumptions, `sr_machine_stmt` and `sr_inO_stmt` only $m \ge 1$, `sr_H_le_stmt` only
  $\delta \ge 0$ (all stronger than the written proof; the proofs go through under those assumptions). `sr_fail_stmt` carries all the assumptions of the written proof (the upper limit of $\delta$ is
  not used in the proof, but it matches the statement of the written proof).
* $\rho_\delta$: before: $\min_{\lambda \ge 0}e^{\lambda\delta}\tfrac12(1.5^\lambda + 0.5^\lambda)$. After: `rhoDelta δ := sInf (… '' Ici 0)`
  (equivalent, since the minimum exists). `sr_tail_stmt` also gives the form "for every $\lambda \ge 0$", in line with `R3/LexMax`.
* $\Pr(S_{m+1} + \delta(m+1) > 0)$: after: `tailPr (m+1) (-(δ * (m+1)))` ($S_n > t \iff 2^ne^t < 3^a$, $a \sim \mathrm{Bin}(n, 1/2)$).
* $\limsup$: before: $\limsup_{N\to\infty}\log c^*(2,N)/\log N \le -\gamma$. After: the same form as `lexmax_cor_stmt` of `R3/LexMax`, "for every
  $\varepsilon > 0$ there is $N_0$ such that $c^*(2,N) \le N^{-\gamma+\varepsilon}$ for $N \ge N_0$" (equivalent since $c^* \ge 0$: where $c^* = 0$,
  the right-hand side is positive regardless of the convention for $\log$).
* "For some absolute constant $C$, for large $N$": `∃ C, 0 < C ∧ ∃ N0, ∀ N ≥ N0`. The explicit form uses the explicit values of the constants.
* The sum in the upper bound on the number of states: $\sum_{i=0}^{m-1}\min(2^i, (m+1)^32^{m-i})^2$ of the written proof is put into `srBound` as is (natural-number `min`).
  $V = \tfrac12(m+1)(m+2)$ is natural-number division (exact).
* The correction of the "effective exponent 0.030" (in the table of the written proof) is not put into the statements. It is kept here as a note, split into
  a numerical part (facts of the table for $m \le 12$) and an assessment (rejecting the asymptotic extrapolation):
  - Numerical ($m \le 12$): the ratios of consecutive minimal numbers of states of LEXMAX for $m = 7 \to 12$ are 2.88, 3.17, 2.99, 3.10, 3.10 (geometric mean 3.045,
    0.031 when converted to an exponent). $\div 3^m$ goes from 6.25 to 7.02 for $m = 8 \to 12$. The ratios of the classes of stage 1 alone are 3.83, 3.28, 3.46, 3.52, and their shares are
    22%, 25%, 29% ($m = 10, 11, 12$). Within the range, the overall ratio does not contradict the estimate "of order $3^m$".
  - Assessment: the asymptotic effective exponent is smaller than 0.030 (if stage 1 dominates, between $c/\log_2 3.5 \approx 0.028$ and $c/2$). What can be said is only
    "the extrapolation 0.030 from $m \le 7$ is doubtful as an asymptotic value".
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## 1. Constants -/

/-- The binary entropy $h(p) = -p\log_2 p - (1-p)\log_2(1-p)$. -/
noncomputable def binEnt (p : ℝ) : ℝ := -(p * Real.logb 2 p) - (1 - p) * Real.logb 2 (1 - p)

/-- The Terras exponent $c = 1 - h(\log_3 2) = 0.0500444\ldots$. -/
noncomputable def cT : ℝ := 1 - binEnt (Real.logb 3 2)

/-- $\lambda_0 = \log_3(\ln 2/\ln 1.5) = 0.4880771\ldots$ (the minimizer of `mgf`; $3^\lambda = \log 2/\log 1.5$ in the written proof). -/
noncomputable def lam0 : ℝ := Real.logb 3 (Real.log 2 / Real.log (3 / 2))

/-- $\rho_\delta = \min_{\lambda \ge 0}e^{\lambda\delta}\tfrac12(1.5^\lambda + 0.5^\lambda)$ (`SRUp.sr_fail`). -/
noncomputable def rhoDelta (δ : ℝ) : ℝ := sInf ((fun l : ℝ => Real.exp (l * δ) * mgf l) '' Set.Ici 0)

/-- The explicit constant of the third claim of the corollary, $C = e^{2\lambda_0}2^c(2/\ln 2)^{4c} \approx 3.40$. -/
noncomputable def srC : ℝ := Real.exp (2 * lam0) * (2 : ℝ) ^ cT * (2 / Real.log 2) ^ (4 * cT)

/-! ## 2. The construction SR -/

/-- $S_j(r) + \delta j = a_j\log 3 - j\log 2 + \delta j$ ($a_j$ is `oddCnt r j`). -/
noncomputable def srTerm (δ : ℝ) (r j : ℕ) : ℝ :=
  (oddCnt r j : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 + δ * (j : ℝ)

/-- $\psi(r) = \max_{0 \le j \le m}(S_j(r) + \delta j)$ ($\ge 0$, from the term $j = 0$). -/
noncomputable def psiSR (m : ℕ) (δ : ℝ) (r : ℕ) : ℝ :=
  (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (fun j => srTerm δ r j)

/-- $\alpha_r = \lceil De^{\psi(r)}\rceil$. -/
noncomputable def alphaSR (m : ℕ) (δ : ℝ) (D : ℕ) (r : ℕ) : ℕ :=
  ⌈(D : ℝ) * Real.exp (psiSR m δ r)⌉₊

/-- $\Phi(x) = \alpha_{x \bmod 2^m}\lfloor x/2^m\rfloor$. -/
noncomputable def PhiSR (m : ℕ) (δ : ℝ) (D : ℕ) (x : ℕ) : ℕ :=
  alphaSR m δ D (x % 2 ^ m) * (x / 2 ^ m)

/-- **The order of the construction SR**: $y \prec x \iff \Phi(y) < \Phi(x)$. -/
def srRel (m : ℕ) (δ : ℝ) (D : ℕ) (y x : ℕ) : Prop := PhiSR m δ D y < PhiSR m δ D x

/-- $H = \max_{r < 2^m}\alpha_r$. -/
noncomputable def srH (m : ℕ) (δ : ℝ) (D : ℕ) : ℕ := (Finset.range (2 ^ m)).sup (alphaSR m δ D)

/-- $V = \tfrac12(m+1)(m+2)$ (the number of pairs $(J, a_J)$ with $a_J \le J \le m$). -/
def srV (m : ℕ) : ℕ := (m + 1) * (m + 2) / 2

/-- The upper bound on the number of states in the written proof (fine form) $\sum_{i=0}^{m-1}\min(2^i, (m+1)^32^{m-i})^2 + V^2(2H+2)$. -/
def srBound (m H : ℕ) : ℕ :=
  (∑ i ∈ Finset.range m, (min (2 ^ i) ((m + 1) ^ 3 * 2 ^ (m - i))) ^ 2) + srV m ^ 2 * (2 * H + 2)

/-- The upper bound on the number of states in the written proof (coarse form) $m(m+1)^32^m + V^2(2H+2)$. -/
def srBoundCoarse (m H : ℕ) : ℕ := m * (m + 1) ^ 3 * 2 ^ m + srV m ^ 2 * (2 * H + 2)

/-- $\widehat N_m = 2m(m+1)^32^m$ (an explicit monotone upper bound, used in the corrected proof). -/
def hatN (m : ℕ) : ℕ := 2 * m * (m + 1) ^ 3 * 2 ^ m

/-! ## 3. `SRUp.rho*_eq` -/

/-- **`SRUp.rho*_eq`, first half** (proved in the written proof): $\mathrm{mgf}(\lambda) = \mathbb Ee^{\lambda X}$ ($X = \xi\log 3 - \log 2$, $\xi$ a Bernoulli variable
with probability 1/2) attains its minimum $2^{-c}$ at $\lambda_0 > 0$ ($c = 1 - h(\log_3 2)$). The written proof puts the minimum in $t = \lambda\log 3$ at $e^t = p/(1-p)$
($p = \log_3 2$) and obtains the value $\tfrac12p^{-p}(1-p)^{-(1-p)} = 2^{-(1-h(p))}$. The statement asserts the minimum over **all real** $\lambda$
(the minimum in the written proof is already over all $t$ ($e^t = p/(1-p)$, and $t > 0$ since $p > 1/2$), so the form over all reals is equivalent to the written proof, not stronger. `0 < lam0` is
$t > 0$ of the written proof). -/
def rho_eq_stmt : Prop :=
  0 < lam0 ∧ mgf lam0 = (2 : ℝ) ^ (-cT) ∧ ∀ l : ℝ, (2 : ℝ) ^ (-cT) ≤ mgf l

/-- **`SRUp.rho*_eq`** (in the notation of `R3/LexMax`): $\rho := \inf_{\lambda > 0}\mathrm{mgf}(\lambda)$ (`rhoStar`) is $2^{-c}$. -/
def rhoStar_eq_stmt : Prop := rhoStar = (2 : ℝ) ^ (-cT)

/-- **`SRUp.rho*_eq`, second half** (the written proof: "hence $\rho = 2^{-c}$ and $\log(1/\rho)/\log 4 = c/2$"). -/
def rho_logb4_stmt : Prop := Real.logb 4 (1 / rhoStar) = cT / 2

/-- **Corollary of `SRUp.rho*_eq`**: the corollary `lexmax_cor_stmt` of LEXMAX in `R3/LexMax` with $\lambda = \lambda_0$ substituted ($\log_4\mathrm{mgf}(\lambda_0) = -c/2$ is
`rho_logb4_stmt`). For every $\varepsilon > 0$ there is $N_0$ such that $c^*(2,N) \le N^{-c/2+\varepsilon}$ for $N \ge N_0$. **The statement itself is
a weak claim that follows at once from `sr_cor2_stmt`, and it does not distinguish where the bound comes from (the base 4)**. The line of the written proof "the factor one half comes … from the base 4 of the upper bound
$N_m \le \tfrac13 4^m(1+o(1))$ on the number of states of LEXMAX" is an explanatory sentence and is not a formal claim. -/
def lexmax_cor_half_stmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → cStar 2 N ≤ (N : ℝ) ^ (-(cT / 2) + ε)

/-- **Corollary of `SRUp.rho*_eq`** (the direction of rounding in "the exponent 0.025 is $c/2$"): $0.025 < c/2$, that is, $1/20 < c$. -/
def cT_gt_stmt : Prop := (1 / 20 : ℝ) < cT

/-! ## 4. `SRUp` -/

/-- **`SRUp.sr_order`, first half**: $\prec$ is transitive, irreflexive and well-founded (the pullback of $<$ by $\Phi\colon\mathbb N \to \mathbb N$).
The written proof states it under the assumptions on the parameters of the construction, but the proof does not depend on the parameters, so no assumptions are attached (stronger form). -/
def sr_order_stmt : Prop :=
  ∀ (m : ℕ) (δ : ℝ) (D : ℕ),
    (∀ x y z, srRel m δ D x y → srRel m δ D y z → srRel m δ D x z) ∧ (∀ x, ¬ srRel m δ D x x) ∧
      WellFounded (srRel m δ D)

/-- **`SRUp.sr_machine`** (and "automatic in base 2 with least-significant-digit alignment" of `SRUp.sr_order`): $m \ge 1$. There is a complete deterministic machine that recognizes $\prec$,
treats appending in the same way, and has at most $\sum_{i<m}\min(2^i, (m+1)^32^{m-i})^2 + V^2(2H+2)$ states ($H = \max_r\alpha_r$)
(the written proof: "there is a machine with $N_m$ states and $N_m \le$"; the same). No assumptions on $\delta$ or $D$ are needed (stronger form). -/
def sr_machine_stmt : Prop :=
  ∀ (m : ℕ) (δ : ℝ) (D : ℕ), 1 ≤ m → ∃ (σ : Type) (_ : Fintype σ) (M : DFA (ℕ × ℕ) σ),
    Fintype.card σ ≤ srBound m (srH m δ D) ∧ PadRecognizedBy 2 (srRel m δ D) M

/-- **Summary of `SRUp.sr_order` and 3**: if $m \ge 1$, then $\prec \in \mathcal O(2, \texttt{srBound}\ m\ H)$. -/
def sr_inO_stmt : Prop :=
  ∀ (m : ℕ) (δ : ℝ) (D : ℕ), 1 ≤ m → OClass 2 (srBound m (srH m δ D)) (srRel m δ D)

/-- **`SRUp.sr_machine`** ($H \le D(1.5e^\delta)^m + 1$; the reason is $S_j + \delta j \le j(\log 1.5 + \delta)$, from $a_j \le j$).
The only assumption is $\delta \ge 0$. -/
def sr_H_le_stmt : Prop :=
  ∀ (m : ℕ) (δ : ℝ) (D : ℕ), 0 ≤ δ → (srH m δ D : ℝ) ≤ (D : ℝ) * ((3 / 2 : ℝ) * Real.exp δ) ^ m + 1

/-- **`SRUp.sr_machine`** (the second inequality): fine form $\le$ coarse form (each layer is $\le (m+1)^32^m$ by $\min(a,b)^2 \le ab$). -/
def sr_bound_le_stmt : Prop := ∀ m H : ℕ, srBound m H ≤ srBoundCoarse m H

/-- **`SRUp.sr_fail`** (the first inequality): if $m \ge 1$, $0 < \delta < \tfrac12\log\tfrac43$, and $D \ge 1/\delta$ is an integer, then
$\bar d(E_\prec) \le \Pr(S_{m+1} + \delta(m+1) > 0)$ ($S_n$ is the walk of independent uniform parities $\sum_{i<n}(\xi_i\log 3 - \log 2)$).
All the assumptions of the written proof are attached (the upper limit of $\delta$ is not used in the proof). -/
def sr_fail_stmt : Prop :=
  ∀ (m : ℕ) (δ : ℝ) (D : ℕ), 1 ≤ m → 0 < δ → δ < Real.log (4 / 3) / 2 → 1 / δ ≤ (D : ℝ) →
    UDLeR (EPrec (srRel m δ D)) (tailPr (m + 1) (-(δ * ((m : ℝ) + 1))))

/-- **`SRUp.sr_fail`** (the second inequality, Chernoff): for $\delta \ge 0$ and $n \ge 0$, $\Pr(S_n + \delta n > 0) \le \rho_\delta^n$, and for every
$\lambda \ge 0$ it is $\le (e^{\lambda\delta}\mathrm{mgf}(\lambda))^n$ (the same "for every $\lambda$" form as `lexmax_tail_stmt` of `R3/LexMax`). -/
def sr_tail_stmt : Prop :=
  ∀ (n : ℕ) (δ : ℝ), 0 ≤ δ →
    tailPr n (-(δ * (n : ℝ))) ≤ rhoDelta δ ^ n ∧
      ∀ l : ℝ, 0 ≤ l → tailPr n (-(δ * (n : ℝ))) ≤ (Real.exp (l * δ) * mgf l) ^ n

/-- **`SRUp.sr_fail`** ($\rho_\delta \le \rho e^{\lambda_0\delta}$ of `SRUp.sr_fail`, and $\delta < \tfrac12\log\tfrac43 \Rightarrow \rho_\delta < 1$):
for $\delta \ge 0$, $0 < \rho_\delta \le 2^{-c}e^{\lambda_0\delta}$, and moreover $\rho_\delta < 1$ if $\delta < \tfrac12\log\tfrac43$. -/
def rho_delta_stmt : Prop :=
  ∀ δ : ℝ, 0 ≤ δ →
    0 < rhoDelta δ ∧ rhoDelta δ ≤ (2 : ℝ) ^ (-cT) * Real.exp (lam0 * δ) ∧
      (δ < Real.log (4 / 3) / 2 → rhoDelta δ < 1)

/-- **`SRUp.sr_cor*`** (the first claim): for each $\delta \in (0, \tfrac12\log\tfrac43)$,
$\limsup_N\log c^*(2,N)/\log N \le -\log_2(1/\rho_\delta)$ (in the "for every $\varepsilon > 0$" form). $D$ is chosen from $\delta$ (for example $\lceil 1/\delta\rceil$). -/
def sr_cor1_stmt : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < Real.log (4 / 3) / 2 → ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    cStar 2 N ≤ (N : ℝ) ^ (-(Real.logb 2 (1 / rhoDelta δ)) + ε)

/-- **`SRUp.sr_cor*`** (the second claim): $\limsup_{N\to\infty}\log c^*(2,N)/\log N \le -c = -(1 - h(\log_3 2))$. -/
def sr_cor2_stmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → cStar 2 N ≤ (N : ℝ) ^ (-cT + ε)

/-- **`SRUp.sr_cor*`** (the third claim): for some absolute constant $C$ and for large $N$,
$c^*(2,N) \le CN^{-c}(\log N)^{4c}$ ($\delta = 1/m$, $D = m$). -/
def sr_cor3_stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    cStar 2 N ≤ C * (N : ℝ) ^ (-cT) * Real.log (N : ℝ) ^ (4 * cT)

/-- **A part for `SRUp.sr_cor*`: the uniformity of $m_1$** ($m_1 = 11$ does not depend on $\delta$): if $m \ge 11$, $\delta = 1/m$, $D = m$, then
$N_m \le \widehat N_m$ (`srBound m H ≤ hatN m`). The claim of the proof ($g(m) \le 1$, $g$ is decreasing for $m \ge 4$, $g(11) < 0.81$) that replaces the remark of the written proof
"(for $\delta = 1/m$ one needs to write that $m_1$ does not depend on $\delta$ … numerically $m_1 = 11$ …)".
It replaces $N_m$ of the written proof by the upper bound `srBound` (`sr_machine_stmt`), and is weaker than the intermediate inequality $V^2(2H+2) \le m(m+1)^32^m$ of that proof.
This is the form needed for the corollary. -/
def sr_m1_stmt : Prop :=
  ∀ m : ℕ, 11 ≤ m → srBound m (srH m (1 / (m : ℝ)) m) ≤ hatN m

/-- **`SRUp.sr_cor*`** (explicit form of the third claim): for $N \ge \widehat N_{11} = 77{,}856{,}768$,
$c^*(2,N) \le e^{2\lambda_0}2^c(2/\ln 2)^{4c}\,N^{-c}(\log N)^{4c}$. Contains `sr_cor3_stmt`.
Sanity note: the right-hand side is at least 1 for $N \lesssim 9.6\times10^{16}$, and in that range the bound is trivial from $c^* \le 1$ (numerical; this is not an error). -/
def sr_cor3_explicit_stmt : Prop :=
  ∀ N : ℕ, hatN 11 ≤ N → cStar 2 N ≤ srC * (N : ℝ) ^ (-cT) * Real.log (N : ℝ) ^ (4 * cT)

/-! ## 5. The class $\mathcal P^{\mathrm{aff}}$ (the parenthetical remark of the written proof, and the update of the open problems) -/

/-- **The parenthetical remark** of the written proof ("it lies in the class $\mathcal P^{\mathrm{aff}}$ of affine potentials:
$\Phi(x) = (\alpha_r/2^m)x - \alpha_r r/2^m$"): if $D \ge 1$, SR lies in the class $\mathcal P^{\mathrm{aff}}$ (`InAff`,
with $\tau$ constant). -/
def sr_inAff_stmt : Prop := ∀ (m : ℕ) (δ : ℝ) (D : ℕ), 1 ≤ D → InAff (srRel m δ D)

/-- **The upper side of** "in the class of affine potentials, $N^{-1.0073-o(1)} \le c^*_{\mathrm{aff}}(2,N) \le N^{-c+o(1)}$" in the written proof:
in the class equivalent to the written proof (`cStarAffPos` of `R3/LexMax`), $c^*_{\mathrm{aff}}(2,N) \le N^{-c+\varepsilon}$.
A form that could be added (optional; not added to the statement): `cStarAff 2 N ≤ N^{-c+ε}`. `sr_inAff_stmt` states `InAff` on
all of $\mathbb N$, so it is true, and by `cStarAffPos ≤ cStarAff` it contains the present statement (an upper bound is stronger when stated for the smaller class). It pairs with the second
term (`cStarAff`, $-1/40$) of `aff_lb3_stmt` of `R3/LexMax`. -/
def sr_aff_cor_stmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → cStarAffPos 2 N ≤ (N : ℝ) ^ (-cT + ε)

/-! ## 6. Numerical values (optional; numerical claims of the written proof; outside the claims of the proof) -/

/-- **Numerical** (the value $c = 0.05004447\ldots$ of the written proof and the bound "$\le -0.050044$"): $0.050044 < c < 0.050045$. -/
def cT_num_stmt : Prop := (50044 / 1000000 : ℝ) < cT ∧ cT < 50045 / 1000000

/-- **Numerical** ($\lambda_0 = 0.48808$ of the written proof): $0.48807 < \lambda_0 < 0.48808$. -/
def lam0_num_stmt : Prop := (48807 / 100000 : ℝ) < lam0 ∧ lam0 < 48808 / 100000

/-- **Numerical** ($C \approx 3.40$): $3.39 < C < 3.41$. -/
def srC_num_stmt : Prop := (339 / 100 : ℝ) < srC ∧ srC < 341 / 100

end Collatz.Buchi.R3.SRUp
