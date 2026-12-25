/-
Lean statements of `R3/F8a` (theorem `F8a.topband` and corollary `F8a.topwait`).
Imports `R3/F3/Statements.lean` of `R3/F3`.
Prior work: for base 2, Corollary 9 of Mangano's manuscript (with the same band constant); for the bases $2^e$ the form follows from it by simulation. For bases that are not powers of 2, none was found in the sources checked.

Source: the written proofs of theorem `F8a.topband`, corollary `F8a.topwait`, and the lemma of module `U_ETA` and the top-splice lemma (module `U_TSPL`).
The first step of the written proof uses theorem `F56.wtop` as a hypothesis, and $N$ is the number of states of a total DFA.
Theorem `F56.wtop` is in Lean (`R3.F56.wtop`, `Paper.r3_F6_wtop`).

**Orientation convention**: Lean's `R y x` is the written proof's "$y \prec x$". The leading-digit-aligned pair word is the existing `TopShort.encTop` (`none` is the blank $\square$,
and the DFA reads from the most significant digit).

**Differences from the written proof (before, after, reason)**:
* Domain of the relation: the written proof has "a relation on $\mathbb N$". The strongest form `topband_stmt` assumes recognition, transitivity and well-foundedness only on pairs of positive integers
  (`AutoOn (TopShort.encTop k)`, `TransPos`, `WFPos` of `R3/F22a`, the same style as TW there). The written proof's form (the existing
  `TopShort.RelRecognizedTop`, transitivity on `ℕ` and `WellFounded R`) is `topbandRec_stmt` (a corollary). The constant is the same $N$.
* Padding: blank padding, as in the written proof (with leading-digit alignment, zero padding changes the values, so no other form is given).
* Corollary `F8a.topwait`: as in `R3/F3`, "$r_n \ge 1$" and "$n < 2\ell_k(x)$" are added (they follow from the hypotheses and (a), so it is equivalent to the written proof's corollary).

This file has no `sorry` and no new axioms.
-/
import CollatzProof.Buchi.R3.F3.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.F8a

open Collatz.Buchi Collatz.Buchi.R3.F22a Collatz.Buchi.R3.F3

universe u

/-- The written proof's $L^{\uparrow} := ((2k+2)N)^r$. -/
def Ltop (k N r : ℕ) : ℕ := ((2 * k + 2) * N) ^ r

/-- **Theorem `F8a.topband`** (written proof). The strongest form. All hypotheses: the base $k \ge 2$ (every base $k \ge 2$, including the bases that are not powers of 2
and the bases $2^e$). $R$ is represented on pairs of positive integers by a total $N$-state DFA `A` ($N$ = `Fintype.card σ`) **reading from the most significant digit**
the leading-digit-aligned word (`TopShort.encTop`: tops aligned, the low end of the shorter one padded with $\square$). $R$ is transitive and well-founded on the positive integers
(irreflexivity is not assumed). $B \ge 0$, $r \ge 1$, $K \ge \ell_k(B) + 1$. Conclusion: there is an $x$ that has a failure of length $r$, with
$K \le \ell_k(T^i(x)) \le K + r + ((2k+2)N)^r - 1$ for $0 \le i \le r$. The constants depend only on $k, N, r$ (not on $B, K, R$).
Order of the quantifiers: $\forall k, \mathcal A, R$; $\forall B, r, K$; $\exists x$. Transitivity and well-foundedness are used only in the first step (theorem `F56.wtop`, `R3.F56.wtop`);
the cutting steps use only the DFA and the shape of $T$. -/
def topband_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (TopShort.encTop k) R A →
      TransPos R → WFPos R → ∀ (B r K : ℕ), 1 ≤ r → ell k B + 1 ≤ K →
        ∃ x, BandFail k R B K r (Ltop k (Fintype.card σ) r) x

/-- **Theorem `F8a.topband`** in the written proof's form (the existing `TopShort.RelRecognizedTop`: all pairs including 0; transitivity on `ℕ` and
`WellFounded R`; the hypothesis type of theorem `F56.wtop`, `R3.F56.wtop_stmt`). -/
def topbandRec_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ∀ (B r K : ℕ), 1 ≤ r → ell k B + 1 ≤ K →
        ∃ x, BandFail k R B K r (Ltop k (Fintype.card σ) r) x

/-- **Corollary `F8a.topwait`** (written proof). The hypotheses are those of `F8a.topband` ($B \ge 0$).
$r_n := \max\{r \ge 0 \mid 4((2k+2)N)^r \le n\}$, $n_0 := \max(4(2k+2)N, 2\ell_k(B))$. Conclusion: for every $n \ge n_0$ there is an $x$ with
$n - r_n - ((2k+2)N)^{r_n} < \ell_k(x) \le n$ ($\ell_k(x) > n/2$) that has a failure of length $r_n$. -/
def topwait_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (TopShort.encTop k) R A →
      TransPos R → WFPos R → ∀ (B n : ℕ), max (4 * ((2 * k + 2) * Fintype.card σ)) (2 * ell k B) ≤ n →
        WaitConc k R B ((2 * k + 2) * Fintype.card σ) n

/-- Corollary `F8a.topwait` in the written proof's form (`RelRecognizedTop`). -/
def topwaitRec_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ∀ (B n : ℕ),
        max (4 * ((2 * k + 2) * Fintype.card σ)) (2 * ell k B) ≤ n →
          WaitConc k R B ((2 * k + 2) * Fintype.card σ) n

/-- **A reformulation of corollary `F8a.topwait`** (written proof): if $c < 1/\ln((2k+2)N)$ (both logarithms natural), then for every sufficiently large
$n$ there is a point of width greater than $n/2$ and at most $n$ whose orbit stays above $B$ for $r$ steps and does not go down for $r \ge c\ln n$ steps.
(As for `q1waitLog_stmt` of `R3/F3`, the written proof's form "every point of width at most $n$" is trivial because of the period of $x = 1, 2$, so it is written
in the existence form, which has content.) -/
def topwaitLog_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (TopShort.encTop k) R A →
      TransPos R → WFPos R → ∀ c : ℝ, c < 1 / Real.log ((2 * k + 2) * Fintype.card σ) → ∀ B : ℕ,
        ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∃ x r : ℕ, ell k x ≤ n ∧ n < 2 * ell k x ∧
          c * Real.log n ≤ r ∧ Fails R B x r

/-- **The $x$-form of corollary `F8a.topwait`** (**an additional corollary, not in the written proof of `F8a.topband`**; the statement of `R3/F3` that "a wait of $c'\log\log x$ steps cannot be guaranteed",
transferred to leading-digit alignment; $c' < 1/\ln((2k+2)N)$, natural logarithm): for every $X$ there is $x \ge X$ whose orbit stays above $B$ for $r$ steps and
does not go down for $r \ge c'\ln\ln x$ steps. -/
def topwaitLogLog_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (TopShort.encTop k) R A →
      TransPos R → WFPos R → ∀ c : ℝ, c < 1 / Real.log ((2 * k + 2) * Fintype.card σ) → ∀ B X : ℕ,
        ∃ x r : ℕ, X ≤ x ∧ c * Real.log (Real.log x) ≤ r ∧ Fails R B x r

/-! ## Proofs of the corollaries (no `sorry`) -/

lemma topbandRec_of_topband : topband_stmt.{u} → topbandRec_stmt.{u} :=
  fun h _ _ _ hk _ _ hA ht hw B r K hr hK =>
    h hk (autoOn_top hA) (transPos_of_trans ht) (wfPos_of_wf hw) B r K hr hK

lemma topwaitRec_of_topwait : topwait_stmt.{u} → topwaitRec_stmt.{u} :=
  fun h _ _ _ hk _ _ hA ht hw B n hn =>
    h hk (autoOn_top hA) (transPos_of_trans ht) (wfPos_of_wf hw) B n hn

end Collatz.Buchi.R3.F8a
