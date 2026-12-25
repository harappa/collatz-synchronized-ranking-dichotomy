import CollatzProof.Buchi.R3.R5A.Statements
import CollatzProof.Buchi.R3.R5A.U_U0
import CollatzProof.Buchi.R3.R5E.Defs
import Mathlib.Analysis.Convex.Topology
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Statements of `R3/R5N`: `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*`

The source in the written proof is Proposition `R5N.r5L_*`, Corollary `R5N.r5Lp`, Lemma `R5N.r5M`, Corollary `R5N.r5Lpp_*`, Lemma `R5N.r5N_*` and Corollary `R5N.r5O`.

Correspondence:

* Lemma `R5N.r5N_*`, parts 1 and 2, remark 1: `r5N_1_stmt` (measure form), `r5N_1C_stmt` (combinatorial form), `r5N_2_stmt`, `r5N_note1_stmt`.
* Corollary `R5N.r5O` (and the context-free case of its "in particular"): `r5O_stmt`, `r5OC_stmt`, `r5O_cf_stmt`.
* Corollary `R5N.r5Lp` (rational vertices; algebraic vertices assuming Baker's theorem): `r5Lp_stmt`, `r5LpC_stmt`, `r5Lp_alg_stmt`, `r5Lp_algC_stmt`.
* Corollary `R5N.r5Lpp_*`, parts 1–3: `r5Lpp_1_stmt`, `r5Lpp_2_stmt`, `r5Lpp_3_stmt`.
* Proposition `R5N.r5L_*`, parts 1 and 2, and the remark (the strengthening by Baker): `r5L_1_stmt`, `r5L_1C_stmt`, `r5L_2_stmt`, `r5L_2C_stmt`, `r5L_baker_stmt`,
  `r5L_bakerC_stmt`.
* A further lemma and a further fact of the written proof (on the same setting) are outside these statements.
* Upstream claims used by the chain of proofs, outside the list above (not in `R5A`): Lemma `R5N.r5M` (the power lemma) `r5M_stmt`, Lemma `R5N.r5J` (the form for positive integers)
  `r5J_stmt`, the combinatorial form `r5F1C_stmt` of `R5N.r5F1*` and the first and third items of its measure form `r5F1M_stmt`, the combinatorial form `r5H1C_stmt` of
  `R5N.r5H1*` and its measure form `r5H1_stmt` (the same statement as `r5H_1_stmt` of `R5E`), and the bridge between measure and combinatorics `freqSet_bridge_stmt`.
* Hypotheses on external theorems (weakened to the forms the proofs actually use): the case of logarithms of
  primes of Baker's theorem, `BakerPrimesOn S` (with $S = \{p\} \cup \mathcal P$ or $\mathcal P$ depending on the statement), and the form of the
  hull of frequencies given by Parikh's theorem, `ParikhHullHyp`. The original forms `BakerHyp`, `ParikhHyp` (transcriptions of the theorems) are
  kept as definitions, and `BakerHyp → BakerPrimeHyp`, `ParikhHyp → ParikhHullHyp` are proved in Lean (statements `bakerPrimeHyp_of_bakerHyp_stmt`,
  `parikhHull_of_parikh_stmt`). As for primary sources, Baker's theorem was checked against one (see the docstring of `BakerHyp`); Parikh's theorem
  has not been checked (a check against secondary sources is to be done). `ParikhHullHyp` also follows from the pumping lemma (`CFPump.cfPump`,
  `parikhHull_of_pump_stmt`), so the external hypothesis of `r5O_cf_stmt` can be removed (the unconditional form `CFPump.r5O_cf_uncond`).

**Family and hypotheses** (written every time): (P2): $p$ is prime, $K \ge 1$, $M' \ge 2$, $\gcd(p, M') = 1$, $M = p^KM'$, each class $s \bmod M$ has a branch
$(A_s, b_s, d_s)$ ((G1) $A_s \ge 1$, $\gcd(A_s, d_s) = 1$, (F2) $d_s \mid M$, (F3), (F4)), $\gcd(A_s, M') = 1$ for every branch, **every class is active**
(`P2Map` of `R5A`). $\mathcal O$ is `InO` of `R5A` (the tree is infinite, and neither (FG) nor any of the three witnesses of `R5A.r5B_*` holds; equivalent to the
paper's form $\{\text{the tree is infinite}\} \cap \{\gamma = 1\} \cap \{\text{there is no nonnegative loop with } \mu = 1\}$: `O_paper_stmt` of `R5E`).
(a) is `CondA` of `R5A` (for **one base** $k \ge 2$: a rank that is automatic (synchronous graph, least-significant-digit
alignment), with finite fibres, descending at every step, with finitely many exceptions; the relation is the pullback of $<$, hence
transitive, irreflexive and well-founded). No claim here lets the base vary (only part 3 of `R5N.r5Lpp_*` touches (a), with one base).

**Formulations not identical to the paper (before, after, reason)**. In every case the logical content is equivalent to the paper or stronger:
* Before: $\Sigma_g$ is the set of symbolic paths of points of $\hat{\mathbb Z}_M$, $P' = \{W \mid W^\infty \in \Sigma_g\}$. After: $P'$ is defined by `InSigma`
  of `R5E` (every prefix is a prefix of the path of some positive integer) (`PerWord`). Reason: as in `R5A` and `R5E`, no projective limit is built. Equivalent
  (a remark in `R5E`). That `PerWord` is equivalent to "$W^n$ is in the language for every $n$" is part 1 of Lemma `R5N.r5M` itself (the first item of `r5M_stmt`).
* Before: the set of letter frequencies $\{\varphi(\nu)\}$ ($\nu$ an invariant probability measure on $\Sigma_g$). After: **two forms are given**.
  (i) Measure form: `FreqSet` of `R5E` (a definition on `MeasureTheory.Measure`; `R5E` defined it first, so it is not redefined).
  (ii) Combinatorial form `FreqSetC` $:= \bigcap_{L \ge 1}\mathrm{conv}\{\varphi(u) \mid u \text{ a word of the language of length } L\}$. **Reason
  for the equivalence** (`freqSet_bridge_stmt`): (⊆) for invariant $\nu$, $\nu([s]) = \sum_{\lvert u\rvert = L}\nu([u])\,\varphi_s(u)$
  (by invariance $\nu([s]) = L^{-1}\sum_{i<L}\nu(S^{-i}[s])$), and if $\nu([u]) > 0$ then $u$ is a word
  of the language. (⊇) If $x = \sum_uc_u\varphi(u)$ ($\lvert u\rvert = L$), then with points $\omega_u$ of $\Sigma_g$ having prefix $u$, the empirical
  measure $\mu_L := \sum_uc_uL^{-1}\sum_{i<L}\delta_{S^i\omega_u}$ satisfies $\varphi(\mu_L) = x$ exactly; a weak-* limit point ($\Sigma_g$ is compact;
  `CompactSpace (ProbabilityMeasure E)` in Mathlib's `Prokhorov.lean`) is invariant and, since $\Sigma_g$ is closed with $S\Sigma_g \subseteq \Sigma_g$,
  is carried by $\Sigma_g$ (the third item of `IsInvOn`), and since $\varphi$ is continuous its frequency is $x$ (of Krylov–Bogolyubov type).
  Reason: Mathlib has no pointwise theorem of Birkhoff, so the paper's proof of `R5N.r5N_*` (Birkhoff, ergodic decomposition) cannot be built as it stands.
  In the combinatorial form, `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5L_*`, `R5N.r5Lpp_*` can all be proved without measure theory. The statements in measure form
  follow from the bridge (i) = (ii) and a restatement of the quantity for maximal measures.
* Before: the coordinates of $\mathcal U$ are $\{p\} \cup \mathcal P$. After: the convention of `phiVec` of `R5E` (`ℕ → ℝ`; $\iota$ at coordinate 0, at that of
  a prime $P$ the value $v_P(A'_s) - v_P(d'_s)$, 0 elsewhere). $\mathcal P$ is `PSet` (all primes dividing some $A'_s$ or some $d'_s$). This is an isometric embedding,
  and being a polytope and the rationality or algebraicity of vertices are unchanged (a remark in `R5E`). $\vec u(\nu)$ is the part with coordinates $P \in \mathcal P$.
* Before: Proposition `R5N.r5L_*`, "let $\nu$ be an **ergodic** invariant probability measure maximizing $f$". After: the measure form uses `IsErgMax` of `R5E` (the same as
  the paper). The combinatorial form uses "a point of `FreqSetC` maximizing $f$" (`IsMaxFreqC`, no ergodicity), which is **stronger than the paper** (the frequency
  of an ergodic maximal measure is such a point. Conversely, averaging the paper's claim over the ergodic decomposition extends it to general maximal measures:
  that $\vec u$ is a nonzero point of an orthant of fixed signs is preserved by averaging).
* Before: `R5N.r5H1*` (outside these statements) is "for an **ergodic** invariant probability measure $\nu$ maximizing $f$, $\int\iota\,d\nu = 0$".
  After: the combinatorial form `r5H1C_stmt` is "$\iota \cdot x = 0$ for **every** point $x$ of `FreqSetC` maximizing $f$"
  (no ergodicity), which is **stronger than the paper**. By the ergodic decomposition each component is an ergodic maximal measure with
  $\int\iota = 0$, and so is the average, so it follows from `R5N.r5H1*` in the paper (the same type of strengthening as `IsMaxFreqC`).
* Before: "polytope", "all coordinates of the vertices are rational (algebraic)". After: `RatPolytope` of `R5E` (the convex hull of finitely many rational points) and
  `IsAlgPolytope` of the same form. The vertices lie in the generating finite set and can be taken as the generating set, so they are equivalent.
* Before: part 3 of Corollary `R5N.r5Lpp_*`, "whether (a) holds is determined by a finite procedure". After: as in `r5I_cor_stmt` of `R5A`,
  computability is not put into the statement; instead the form is "the parallel search hits (the tree is finite, (FG), or one of the three
  witnesses)" and "the answer when it hits is correct ((a) ⇔ (FG))". That each stage is a finite check comes from `TreeCheck`, `LoopCheck`
  of `R5A` and the equivalences of `Finite.lean` (reading this as "computability expressed by finite checks" is an expectation, as in `R5A`).
* Before: $\log\gamma = \sup_{W \in P'}\lvert W\rvert^{-1}\log\lambda(W)$. After: `IsLUB` (being the least upper bound; this includes $P' \ne \emptyset$).

**Range of bases**: no claim here quantifies over the base (the (a) in part 3 of `R5N.r5Lpp_*` is `CondA` for one base).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory

/-! ## §1 Words, languages, periodic words -/

/-- The $n$-th power $W^n$ of a word $W$. -/
def wpow {α : Type*} (W : List α) (n : ℕ) : List α := (List.replicate n W).flatten

/-- The periodic sequence $W^\infty$ of a nonempty word $W$ (the letter at time $n$ is $W_{n \bmod \lvert W\rvert}$). -/
def perSeq {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) : ℕ → Fin m :=
  fun n => W[n % W.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hW))

/-- The Parikh vector $\Psi(W)$ of a word (the number of occurrences of each class $s$). -/
def parikh {m : ℕ} (W : List (Fin m)) : Fin m → ℕ := fun s => W.count s

/-- The letter frequency $\varphi(W) = \Psi(W)/\lvert W\rvert$ of a word (0 for the empty word). -/
noncomputable def wfreq {m : ℕ} (W : List (Fin m)) : Fin m → ℝ :=
  fun s => (W.count s : ℝ) / (W.length : ℝ)

/-- The linear functional $h \cdot x = \sum_sh_sx_s$. -/
def dotR {m : ℕ} (h x : Fin m → ℝ) : ℝ := ∑ s, h s * x s

/-- A polytope with algebraic vertex coordinates: the convex hull of finitely many points with algebraic coordinates (the same form as `RatPolytope` of `R5E`). -/
def IsAlgPolytope {ι : Type*} (S : Set (ι → ℝ)) : Prop :=
  ∃ F : Finset (ι → ℝ), (∀ v ∈ F, ∀ i, IsAlgebraic ℚ (v i)) ∧ S = convexHull ℝ (F : Set (ι → ℝ))

section Defs

variable {p K M' : ℕ}

/-- The word of length $n$ of the path of a positive integer $u$, $(u_0 \bmod M, \dots, u_{n-1} \bmod M)$ (a prefix of `orb` of `R5E`). -/
def pathWord (G : P2Map p K M') (u n : ℕ) : List (Fin (p ^ K * M')) :=
  List.ofFn fun i : Fin n => R5E.orb G u i

/-- In the language of $\Sigma_g$: a prefix of the path of some positive integer (equivalent to the written proof's "a finite word occurring in the symbolic
path of a point": $\Sigma_g$ is invariant under $S$, the positive integers are dense, and the condition of following is open and closed). -/
def InLang (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) : Prop :=
  ∃ u, 1 ≤ u ∧ pathWord G u W.length = W

/-- The set $\mathcal L_L$ of words of the language of length $L$. -/
def LangLen (G : P2Map p K M') (L : ℕ) : Set (List (Fin (p ^ K * M'))) :=
  {W | W.length = L ∧ InLang G W}

/-- An element of the written proof's $P'$: a nonempty word $W$ with $W^\infty \in \Sigma_g$ ($\Sigma_g$ is `InSigma` of `R5E`). -/
def PerWord (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) : Prop :=
  ∃ hW : W ≠ [], R5E.InSigma G (perSeq W hW)

/-- $\varphi(P')$. -/
def PerFreq (G : P2Map p K M') : Set (Fin (p ^ K * M') → ℝ) := wfreq '' {W | PerWord G W}

/-- **The combinatorial form of the set of frequencies**, $\bigcap_{L \ge 1}\mathrm{conv}\,\varphi(\mathcal L_L)$ (equal to the measure version `FreqSet` of `R5E`:
`freqSet_bridge_stmt`; see the remark at the top). -/
def FreqSetC (G : P2Map p K M') : Set (Fin (p ^ K * M') → ℝ) :=
  ⋂ (L : ℕ) (_ : 1 ≤ L), convexHull ℝ (wfreq '' LangLen G L)

/-- $\vec\phi$ extended linearly to frequencies: $x \mapsto (\sum_sx_s\vec\phi(s)_i)_i$ (the coordinate convention of `phiVec` of `R5E`). -/
noncomputable def phiLin (G : P2Map p K M') (x : Fin (p ^ K * M') → ℝ) : ℕ → ℝ :=
  fun i => ∑ s, x s * (R5E.phiVec G s i : ℝ)

/-- The combinatorial form $\vec\phi(\texttt{FreqSetC})$ of $\mathcal U$. -/
def USetC (G : P2Map p K M') : Set (ℕ → ℝ) := phiLin G '' FreqSetC G

/-- The weight of a word, $\lambda(W) = \prod_lA_{W_l}/d_{W_l}$. -/
def wt (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) : ℚ := (W.map G.slope).prod

/-- The set of values of the weights of periodic words, $\{\lvert W\rvert^{-1}\log\lambda(W) \mid W \in P'\}$. -/
noncomputable def perVal (G : P2Map p K M') : Set ℝ :=
  {y | ∃ W, PerWord G W ∧ y = Real.log ((wt G W : ℚ) : ℝ) / (W.length : ℝ)}

/-- $f(s) = \log(A_s/d_s)$ (a weight determined by $\omega_0$ alone). -/
noncomputable def fvec (G : P2Map p K M') : Fin (p ^ K * M') → ℝ := fun s => Real.log ((G.slope s : ℚ) : ℝ)

/-- $\iota(s) = e_s - v_s$. -/
noncomputable def iotaVec (G : P2Map p K M') : Fin (p ^ K * M') → ℝ := fun s => (G.iota s : ℝ)

/-- $\mathcal P$: all primes dividing some $A'_s$ or some $d'_s$ (finite; $p \notin \mathcal P$). -/
noncomputable def PSet (G : P2Map p K M') : Finset ℕ :=
  Finset.univ.biUnion fun s => (G.Ap s).primeFactors ∪ (G.dq s).primeFactors

/-- $\ell(\iota, \vec u) = \iota\log p + \sum_{P \in \mathcal P}u_P\log P$ (coordinates as in the convention of `phiVec`). It
does not appear in the statements, but the proof modules `U_FACT1`, `U_FACT2`, `U_L1`, `U_L2`, `U_LP` use it (so it is not to be removed as unused). -/
noncomputable def ellFun (G : P2Map p K M') (y : ℕ → ℝ) : ℝ :=
  y 0 * Real.log p + ∑ P ∈ PSet G, y P * Real.log P

/-- A pure class: $A'_s = d'_s = 1$. -/
def IsPure (G : P2Map p K M') (s : Fin (p ^ K * M')) : Prop := G.Ap s = 1 ∧ G.dq s = 1

/-- The combinatorial form of "a frequency maximizing $f$": a point of `FreqSetC` attaining the maximum of $f \cdot$ on `FreqSetC`. -/
def IsMaxFreqC (G : P2Map p K M') (x : Fin (p ^ K * M') → ℝ) : Prop :=
  x ∈ FreqSetC G ∧ ∀ y ∈ FreqSetC G, dotR (fvec G) y ≤ dotR (fvec G) x

end Defs

/-! ## §2 Hypotheses on external theorems -/

/-- **The form of Baker's theorem that is used** (homogeneous, real form): if the logarithms of positive real algebraic numbers
$\alpha_1, \dots, \alpha_n$ are linearly independent over $\mathbb Q$, then a linear form $\sum_i\beta_i\log\alpha_i$ with real algebraic coefficients
$\beta_i$ is 0 only when every $\beta_i = 0$. Source (**checked against the primary source**): A. Baker, *Transcendental Number Theory*, Cambridge
University Press, 1975, p. 10, Theorem 2.1 ("If $\alpha_1, \dots, \alpha_n$ are non-zero algebraic numbers such that $\log\alpha_1, \dots, \log\alpha_n$
are linearly independent over the rationals, then $1, \log\alpha_1, \dots, \log\alpha_n$ are linearly independent over the field of all algebraic
numbers", footnote "Here the logarithms can take any fixed values"), in the special case where the coefficient of $1$ is $0$, with $\alpha_i > 0$,
real logarithms and real coefficients. The book attributes Theorem 2.1 to Mathematika **13** (1966), 204–16; **14** (1967), 102–7, 220–8. The
main theorem of the 1966 paper (A. Baker, *Linear forms in the logarithms of algebraic numbers*, Mathematika **13** (1966), 204–216; the bibliographic
data were checked in a footnote of the Russian translation) is a quantitative lower bound in homogeneous form, assuming independence over $\mathbb Q$
of $\log\alpha_1, \dots, \log\alpha_n, 2\pi i$. This statement also follows from its Corollary 1 (the homogeneous qualitative form) (for real
logarithms the condition on $2\pi i$ is automatic). The form including $1$ is not in the 1966 paper. What is used here is the form with the $\alpha$
taken to be distinct primes ($p$ and $\mathcal P$) (linear independence over $\mathbb Q$ is proved by unique factorization). It is stated explicitly
as a hypothesis and placed among the hypotheses of the statements that use it (`r5Lp_alg_stmt`, `r5Lp_algC_stmt`, `r5L_baker_stmt`, `r5L_bakerC_stmt`).
`MatveevCor23Hyp` of `TransCh.transCh` (lower bounds for linear forms with integer coefficients) is **not enough** (it does not cover algebraic coefficients). -/
def BakerHyp : Prop :=
  ∀ (n : ℕ) (α β : Fin n → ℝ), (∀ i, 0 < α i ∧ IsAlgebraic ℚ (α i)) →
    LinearIndependent ℚ (fun i => Real.log (α i)) → (∀ i, IsAlgebraic ℚ (β i)) →
    ∑ i, β i * Real.log (α i) = 0 → ∀ i, β i = 0

/-- **The form of Parikh's theorem that is used**: the Parikh image (the set of vectors of letter counts) of a context-free language
over a finite alphabet (`Fin n`) (Mathlib's `Language.IsContextFree`) is semilinear (Mathlib's `IsSemilinearSet`). Source: R. J.
Parikh, *On context-free languages*, J. ACM **13** (1966), no. 4, 570–581, Theorem 2 (p. 573). Checked against the primary source:
the grammars of the original have nonempty right-hand sides of rules (Definitions 2, 3), while Mathlib's `ContextFreeGrammar`
allows empty ones, so this form follows from Theorem 2 together with the removal of empty rules (a textbook
theorem; its number is unchecked) (proof sketch). It is placed among the hypotheses of the corollary remark `r5O_cf_ofParikh`
(`r3w3_F31b_O_cf_ofParikh` of `Paper3`). The form presented is the hypothesis-free `CFPump.r5O_cf_uncond`. Not in Mathlib. -/
def ParikhHyp : Prop :=
  ∀ (n : ℕ) (L : Language (Fin n)), L.IsContextFree →
    IsSemilinearSet ((fun w : List (Fin n) => fun a => w.count a) '' L)

/-- **The form of Baker's theorem that is used (logarithms of distinct primes)** (a weakening): for a finite set $S$ with elements $P$, if
real algebraic numbers $\beta_P$ satisfy $\sum_{P \in S}\beta_P\log P = 0$, then every $\beta_P = 0$. If $S$ consists of distinct primes, this follows from `BakerHyp`
(`bakerPrimeHyp_of_bakerHyp_stmt`; linear independence over $\mathbb Q$ by unique factorization). With at most one prime it is true without external theorems; with
two primes it is equivalent to "$\log P/\log Q$ is not an algebraic number" (the form of a corollary of Gelfond–Schneider); with three or more it is of Baker type. -/
def BakerPrimesOn (S : Finset ℕ) : Prop :=
  ∀ β : ℕ → ℝ, (∀ P ∈ S, IsAlgebraic ℚ (β P)) → ∑ P ∈ S, β P * Real.log P = 0 → ∀ P ∈ S, β P = 0

/-- `BakerPrimesOn` for every finite set of primes. -/
def BakerPrimeHyp : Prop := ∀ S : Finset ℕ, (∀ P ∈ S, P.Prime) → BakerPrimesOn S

/-- `BakerPrimeHyp` follows from `BakerHyp` (a transcription of Baker's theorem) (statement; the proof is in module `R5N.HYP`). -/
def bakerPrimeHyp_of_bakerHyp_stmt : Prop := BakerHyp → BakerPrimeHyp

/-- **The form of the hull of frequencies given by Parikh's theorem** (a weakening): for a context-free language not containing the empty word,
the closed convex hull of the frequencies of its words is a polytope with rational vertices. The premise `[] ∉ L` is not needed for the truth
(in Lean `wfreq [] = 0` is a rational point), but it is included to weaken the hypothesis. -/
def ParikhHullHyp : Prop :=
  ∀ (n : ℕ) (L : Language (Fin n)), L.IsContextFree → [] ∉ L →
    R5E.RatPolytope (closure (convexHull ℝ (wfreq '' {w | w ∈ L})))

/-- `ParikhHyp ⇒ ParikhHullHyp` (statement; proved in module `R5N.HYP`: the closed convex hull of the frequencies of a semilinear set is a polytope with rational vertices). -/
def parikhHull_of_parikh_stmt : Prop := ParikhHyp → ParikhHullHyp

/-- The form, used for the hull of frequencies, of the pumping lemma for context-free languages (of Bar-Hillel–Perles–Shamir type). It is not in Mathlib, so
it is proved without sorry as `CFPump.cfPump` (`R3/CFPump/U_PUMP.lean`) (a route not through the Chomsky normal form).
Source: Y. Bar-Hillel, M. Perles, E. Shamir, *On formal properties of simple phrase structure grammars*, Z. Phonetik Sprachwiss.
Kommunikationsforsch. **14** (1961), 143–172 [hearsay: bibliographic data from memory; the primary source has not been opened]. It is a renaming of
the standard form ($w = uvxyz$, $\lvert vxy\rvert \le p$, $\lvert vy\rvert \ge 1$, for every $i \ge 0$), of the same strength as the standard form.
 -/
def CFPumpHyp : Prop :=
  ∀ (n : ℕ) (L : Language (Fin n)), L.IsContextFree → ∃ c : ℕ, ∀ w ∈ L, c ≤ w.length →
    ∃ x u y v z : List (Fin n), w = x ++ u ++ y ++ v ++ z ∧ 1 ≤ (u ++ v).length ∧ (u ++ y ++ v).length ≤ c ∧
      ∀ k : ℕ, x ++ wpow u k ++ y ++ wpow v k ++ z ∈ L

/-- The hull of frequencies from the pumping lemma (a route not through Parikh's theorem; statement, the proof is in module `R5N.HYP`). -/
def parikhHull_of_pump_stmt : Prop := CFPumpHyp → ParikhHullHyp

/-! ## §3 Lemma `R5N.r5N_*` (the periodic hull) -/

/-- **Lemma `R5N.r5N_*`, part 1 (measure form)**: (P2), every class active. For every $S$-invariant probability
measure $\nu$, $\varphi(\nu) \in \overline{\mathrm{conv}}\,\varphi(P')$; conversely every point of $\overline{\mathrm{conv}}\,\varphi(P')$
is $\varphi$ of some invariant probability measure. Hence $\{\varphi(\nu)\} = \overline{\mathrm{conv}}\,\varphi(P')$ and
$\mathcal U = \vec\phi(\overline{\mathrm{conv}}\,\varphi(P'))$. ($\{\varphi(\nu)\}$ and $\mathcal U$ are `FreqSet` and `USet` of `R5E`.) -/
def r5N_1_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    R5E.FreqSet G = closure (convexHull ℝ (PerFreq G)) ∧
      R5E.USet G = phiLin G '' closure (convexHull ℝ (PerFreq G))

/-- **Lemma `R5N.r5N_*`, part 1 (combinatorial form)**: `FreqSetC` $= \overline{\mathrm{conv}}\,\varphi(P')$, `USetC` $= \vec\phi(\cdots)$.
Together with `freqSet_bridge_stmt` it is equivalent to `r5N_1_stmt`. -/
def r5N_1C_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    FreqSetC G = closure (convexHull ℝ (PerFreq G)) ∧
      USetC G = phiLin G '' closure (convexHull ℝ (PerFreq G))

/-- **Lemma `R5N.r5N_*`, part 2**: (P2), every class active. $\log\gamma = \sup_{W \in P'}\lvert W\rvert^{-1}\log\lambda(W)$
($\gamma$ is `gam` of `R5A`; being the supremum is written with `IsLUB`, which includes $P' \ne \emptyset$). -/
def r5N_2_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), IsLUB (perVal G) (Real.log G.gam)

/-- **Lemma `R5N.r5N_*`, remark 1 (a restatement of $\mathcal O$)**: (P2), every class active.
$g \in \mathcal O$ ⇔ the tree is infinite, $\sup_{W \in P'}\lvert W\rvert^{-1}\log\lambda(W) = 0$, and no $W \in P'$ attains the supremum. -/
def r5N_note1_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    G.InO ↔ ¬ G.TreeFinite ∧ IsLUB (perVal G) 0 ∧ (0 : ℝ) ∉ perVal G

/-! ## §4 Corollary `R5N.r5O` (semilinear Parikh images) -/

/-- **Corollary `R5N.r5O` (measure form)**: (P2), every class active. If $\Psi(P') \subseteq \mathbb N^{\mathbb Z/M}$ is semilinear (Mathlib's
`IsSemilinearSet`: a finite union of linear sets $b + \mathbb Np_1 + \cdots + \mathbb Np_r$), then $\{\varphi(\nu)\}$ and $\mathcal U$ are polytopes with
rational vertices, and $g \notin \mathcal O$. -/
def r5O_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), IsSemilinearSet (parikh '' {W | PerWord G W}) →
    R5E.RatPolytope (R5E.FreqSet G) ∧ R5E.RatPolytope (R5E.USet G) ∧ ¬ G.InO

/-- **Corollary `R5N.r5O` (combinatorial form)**: under the same hypotheses `FreqSetC` and `USetC` are polytopes with rational vertices, and $g \notin \mathcal O$. -/
def r5OC_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), IsSemilinearSet (parikh '' {W | PerWord G W}) →
    R5E.RatPolytope (FreqSetC G) ∧ R5E.RatPolytope (USetC G) ∧ ¬ G.InO

/-- **The "in particular" of Corollary `R5N.r5O`**: (P2), every class active. If $P'$ is a context-free language, then $g \notin \mathcal O$.
A form taking as hypothesis the form of the hull of frequencies given by Parikh's theorem (`ParikhHullHyp`) (originally `ParikhHyp`; the hypothesis is
weakened, which strengthens the statement; the original form follows by `parikhHull_of_parikh_stmt`). The unconditional form is `CFPump.r5O_cf_uncond`
(`ParikhHullHyp` follows from `CFPump.cfPump` and `parikhHull_of_pump_stmt`), and this form is its corollary `CFPump.r5O_cf_of_uncond`.
$P'$ does not contain the empty word (`PerWord` requires $W \ne [\,]$), so it satisfies the premise `[] ∉ L` of `ParikhHullHyp`. -/
def r5O_cf_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), ParikhHullHyp →
    Language.IsContextFree (show Language (Fin (p ^ K * M')) from {W | PerWord G W}) → ¬ G.InO

/-! ## §5 Corollary `R5N.r5Lp` -/

/-- **Corollary `R5N.r5Lp` (measure form, rational vertices)**: (P2), every class active. If $\mathcal U$ (`USet` of `R5E`) is a polytope all of whose vertices have
rational coordinates, then $g \notin \mathcal O$. -/
def r5Lp_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), R5E.RatPolytope (R5E.USet G) → ¬ G.InO

/-- **Corollary `R5N.r5Lp` (combinatorial form, rational vertices)**: if `USetC` is a polytope whose vertices all have rational coordinates, then $g \notin \mathcal O$. -/
def r5LpC_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), R5E.RatPolytope (USetC G) → ¬ G.InO

/-- **The parenthetical of Corollary `R5N.r5Lp` (measure form, algebraic vertices)**: assuming the case of logarithms of primes of Baker's theorem (`BakerPrimesOn`,
$S = \{p\} \cup \mathcal P$; originally `BakerHyp`), $g \notin \mathcal O$ even if the vertices of $\mathcal U$ have algebraic coordinates.
On the route not using `R5N.r5H1*`, the coordinate of $\iota$ enters the vertices, so a set containing $p$ is needed (using `R5N.r5H1*`,
$\mathcal P$ alone suffices; that form is stronger as a statement, but its proof depends on `R5N.r5H1*`. The remark of Proposition `R5N.r5L_*` uses
$\mathcal P$ only). Since $p \notin \mathcal P$ (`Ap` and `dq` are not divisible by $p$), `insert` adds a new element. -/
def r5Lp_alg_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), BakerPrimesOn (insert p (PSet G)) → IsAlgPolytope (R5E.USet G) → ¬ G.InO

/-- **The parenthetical of Corollary `R5N.r5Lp` (combinatorial form)**. -/
def r5Lp_algC_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), BakerPrimesOn (insert p (PSet G)) → IsAlgPolytope (USetC G) → ¬ G.InO

/-! ## §6 Proposition `R5N.r5L_*` -/

/-- **Proposition `R5N.r5L_*`, part 1 (measure form)**: (P2), every class active. Let $g \in \mathcal O$, and let $\nu$ be an ergodic
invariant probability measure on $\Sigma_g$ maximizing $f$ (`IsErgMax` of `R5E`). Then $\vec u(\nu) \ne 0$ (some coordinate
$P \in \mathcal P$ is nonzero). Equivalently, $\nu$ puts positive weight on classes that are not pure. (That such $\nu$ exists
is `R5N.r5F1*` and the beginning of `R5N.r5H1*` in the written proof, outside these statements: the second item of `r5F_1_stmt` of `R5E`.) -/
def r5L_1_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))), G.InO → R5E.IsErgMax G ν →
    (∃ P ∈ PSet G, phiLin G (R5E.freq ν) P ≠ 0) ∧ 0 < ν {ω | ¬ IsPure G (ω 0)}

/-- **Proposition `R5N.r5L_*`, part 1 (combinatorial form)**: if $g \in \mathcal O$, then for every point $x$ of `FreqSetC` maximizing $f$,
$\vec u(x) \ne 0$, and $x_s > 0$ for some class $s$ that is not pure. (Stronger than the written proof's form with ergodic maximal measures: see the remark at the top.)
Whether $\mathcal O$ is empty is an open question in the written proof itself; if it is empty, this statement (and the measure form) is vacuously true.
 -/
def r5L_1C_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (x : Fin (p ^ K * M') → ℝ), G.InO → IsMaxFreqC G x →
    (∃ P ∈ PSet G, phiLin G x P ≠ 0) ∧ ∃ s, ¬ IsPure G s ∧ 0 < x s

/-- **Proposition `R5N.r5L_*`, part 2 (measure form)**: under the same hypotheses $\sum_{P \in \mathcal P}u_P\log P = 0$, and $\vec u(\nu)$ is not a real multiple
of a nonzero vector of $\mathbb Q^{\mathcal P}$. In particular, $\nu$ puts positive weight both on classes with $A'_s > 1$ and on classes with $d'_s > 1$. -/
def r5L_2_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))), G.InO → R5E.IsErgMax G ν →
    (∑ P ∈ PSet G, phiLin G (R5E.freq ν) P * Real.log P = 0) ∧
    (¬ ∃ (t : ℝ) (r : ℕ → ℚ), (∃ P ∈ PSet G, r P ≠ 0) ∧ ∀ P ∈ PSet G, phiLin G (R5E.freq ν) P = t * r P) ∧
    0 < ν {ω | 1 < G.Ap (ω 0)} ∧ 0 < ν {ω | 1 < G.dq (ω 0)}

/-- **Proposition `R5N.r5L_*`, part 2 (combinatorial form)**: if $g \in \mathcal O$, then for every point $x$ of `FreqSetC` maximizing $f$, $\sum_{P}u_P(x)\log P = 0$,
$\vec u(x)$ is not a real multiple of a rational vector, and $x_s > 0$ both on classes with $A'_s > 1$ and on classes with $d'_s > 1$. -/
def r5L_2C_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (x : Fin (p ^ K * M') → ℝ), G.InO → IsMaxFreqC G x →
    (∑ P ∈ PSet G, phiLin G x P * Real.log P = 0) ∧
    (¬ ∃ (t : ℝ) (r : ℕ → ℚ), (∃ P ∈ PSet G, r P ≠ 0) ∧ ∀ P ∈ PSet G, phiLin G x P = t * r P) ∧
    (∃ s, 1 < G.Ap s ∧ 0 < x s) ∧ (∃ s, 1 < G.dq s ∧ 0 < x s)

/-- **The remark of Proposition `R5N.r5L_*` (strengthening by Baker's theorem, measure form)**: assuming the case of logarithms of primes of Baker's theorem (`BakerPrimesOn`,
$S = \mathcal P$; originally `BakerHyp`), under the same hypotheses $\vec u(\nu)$ is also not a real multiple of a nonzero vector with algebraic entries. -/
def r5L_baker_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))), BakerPrimesOn (PSet G) → G.InO →
    R5E.IsErgMax G ν →
    ¬ ∃ (t : ℝ) (β : ℕ → ℝ), (∀ P ∈ PSet G, IsAlgebraic ℚ (β P)) ∧ (∃ P ∈ PSet G, β P ≠ 0) ∧
      ∀ P ∈ PSet G, phiLin G (R5E.freq ν) P = t * β P

/-- **The remark of Proposition `R5N.r5L_*` (combinatorial form)**. -/
def r5L_bakerC_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (x : Fin (p ^ K * M') → ℝ), BakerPrimesOn (PSet G) →
    G.InO → IsMaxFreqC G x →
    ¬ ∃ (t : ℝ) (β : ℕ → ℝ), (∀ P ∈ PSet G, IsAlgebraic ℚ (β P)) ∧ (∃ P ∈ PSet G, β P ≠ 0) ∧
      ∀ P ∈ PSet G, phiLin G x P = t * β P

/-! ## §7 Corollary `R5N.r5Lpp_*` -/

/-- **Corollary `R5N.r5Lpp_*`, part 1**: (P2), every class active. If $A'_s = 1$ for every class, then $g \notin \mathcal O$. -/
def r5Lpp_1_stmt : Prop := ∀ (p K M' : ℕ) (G : P2Map p K M'), (∀ s, G.Ap s = 1) → ¬ G.InO

/-- **Corollary `R5N.r5Lpp_*`, part 2**: if $d'_s = 1$ for every class, then $g \notin \mathcal O$. -/
def r5Lpp_2_stmt : Prop := ∀ (p K M' : ℕ) (G : P2Map p K M'), (∀ s, G.dq s = 1) → ¬ G.InO

/-- **Corollary `R5N.r5Lpp_*`, part 3**: in subclass 1 or 2, whether (a) holds is determined by a finite procedure (the reorganized procedure). In the same form as
`r5I_cor_stmt` of `R5A`: (i) one of the parallel searches hits (the tree is finite, (FG) for some modulus, a neutral loop, an expanding loop, an expanding
cycle of $\Gamma(R_{\le S_0})$); (ii) the answer when it hits is correct, by (a) ⇔ ((FG) for some modulus) (`R5A.r5A` if the tree is finite; if it is infinite,
`R5A.r5B_*`, `R5A.r5C_*`, `R5A.r5I`). That each stage is a finite check comes from `TreeCheck`, `LoopCheck` of `R5A` and `Finite.lean` (see the remark at the top). -/
def r5Lpp_3_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), ((∀ s, G.Ap s = 1) ∨ (∀ s, G.dq s = 1)) →
    (G.TreeFinite ∨ (∃ N, G.FG N) ∨ G.NeutralLoop ∨ G.ExpLoop ∨ G.ExpTrunc) ∧ (G.CondA ↔ ∃ N, G.FG N)

/-! ## §8 Upstream claims used by the chain of proofs (outside the list) -/

/-- **Lemma `R5N.r5M` (the power lemma)** (outside the list, used by the chain): (P2), every class active.
1. For a nonempty word $W$: $W^\infty \in \Sigma_g$ ⇔ $W^n$ is in the language for every $n$.
2. If $g \in \mathcal O$, then the weight of $W \in P'$ is $\lambda(W) < 1$ (the written proof of `R5E.witness_of_periodic` and `R5E.notO_of_sofic` (module `U_F2` of `R3/R5E`)).
3. In particular, if $v, y \in P'$ and positive integers $a, b$ satisfy $\lambda(v)^a\lambda(y)^b \ge 1$, then $g \notin \mathcal O$. -/
def r5M_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    (∀ W : List (Fin (p ^ K * M')), W ≠ [] → (PerWord G W ↔ ∀ n, InLang G (wpow W n))) ∧
    (G.InO → ∀ W, PerWord G W → wt G W < 1) ∧
    (∀ v y : List (Fin (p ^ K * M')), ∀ a b : ℕ, PerWord G v → PerWord G y → 1 ≤ a → 1 ≤ b →
      1 ≤ wt G v ^ a * wt G y ^ b → ¬ G.InO)

/-- **Lemma `R5N.r5J` (the form for positive integers)** (outside the list, used by the chain of part 1 of `R5N.r5L_*`): (P2), every class active, $g \in \mathcal O$;
if a positive integer $z$ and times $n < n'$ satisfy $z_n \equiv z_{n'} \pmod M$ and $\iota_l \ge \min(\iota_n, \iota_{n'})$ for $n \le l \le n'$, then
$\lambda_{n'}(z) < \lambda_n(z)$. -/
def r5J_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (z n n' : ℕ), G.InO → 1 ≤ z → n < n' →
    G.cls (G.step^[n'] z) = G.cls (G.step^[n] z) →
    (∀ l, n ≤ l → l ≤ n' → min (G.lev z n) (G.lev z n') ≤ G.lev z l) →
    G.lam z n' < G.lam z n

/-- **The combinatorial form of `R5N.r5F1*`** (outside the list, used by the chains of `R5N.r5Lp` and `R5N.r5L_*`):
some point of `FreqSetC` attains the maximum of $f \cdot$, and the maximum value is $\log\gamma$. -/
def r5F1C_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    (∃ x, IsMaxFreqC G x) ∧ ∀ x, IsMaxFreqC G x → dotR (fvec G) x = Real.log G.gam

/-- **The combinatorial form of `R5N.r5H1*`** (outside the list, used by the chain of part 2 of `R5N.r5L_*`): if $g \in \mathcal O$, then for
every point $x$ of `FreqSetC` maximizing $f$, $\iota \cdot x = 0$. (**Stronger than the written proof**: all maximal points, without ergodicity;
see the remark at the top. The written proof uses ergodic maximal measures, with the natural extension, Kac's lemma and Birkhoff. Here the route
is through ladders of periodic words, decomposition of records, and a uniform gap in the weights of short loops: modules `U_HP`, `U_HN`.) -/
def r5H1C_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (x : Fin (p ^ K * M') → ℝ), G.InO → IsMaxFreqC G x →
    dotR (iotaVec G) x = 0

/-- **The bridge between measure and combinatorics** (the reason for the equivalence in the remark at the top; outside the
list, used by the statements in measure form): `FreqSet` of `R5E` equals `FreqSetC`, and `USet` of `R5E` equals `USetC`. -/
def freqSet_bridge_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), R5E.FreqSet G = FreqSetC G ∧ R5E.USet G = USetC G

/-- **`R5N.r5H1*` (measure form)** (outside the list; the same statement as `R5E.r5H_1_stmt`, which `R5E` takes as a condition): (P2), every class active,
$g \in \mathcal O$; if $\nu$ is an ergodic invariant probability measure maximizing $f$, then $\int\iota\,d\nu = 0$. It follows from the combinatorial
form `r5H1C_stmt` here and the fact that the frequency of a maximal measure is a maximal point of `FreqSetC` (periodic measures, no Krylov–Bogolyubov).
 -/
def r5H1_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (ν : Measure (ℕ → Fin (p ^ K * M'))), G.InO → R5E.IsErgMax G ν →
    ∫ ω, (G.iota (ω 0) : ℝ) ∂ν = 0

/-- **The first and third items of the measure form of `R5N.r5F1*`** (outside the list; the same statement as the first and third items of
`r5F_1_stmt` of `R5E`): for invariant probability measures $\int f \le \log\gamma$, with equality for ergodic measures maximizing $f$. The second
item (an ergodic maximal measure exists) is not included here (it needs Krylov–Bogolyubov and the ergodic decomposition, or Krein–Milman). -/
def r5F1M_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    (∀ ν, R5E.IsInvOn G ν → ∫ ω, R5E.fval G ω ∂ν ≤ Real.log G.gam) ∧
    ∀ ν, R5E.IsErgMax G ν → ∫ ω, R5E.fval G ω ∂ν = Real.log G.gam

end Collatz.Buchi.R3.R5N
