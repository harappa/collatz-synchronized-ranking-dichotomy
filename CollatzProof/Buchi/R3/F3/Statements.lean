/-
Lean statements of theorem `F3.q1band` and corollary `F3.q1wait`.

Paper proof: theorem `F3.q1band` and corollary `F3.q1wait`, in their improved statements.

Prior work: for base 2 the statement is contained in Corollary 9 of Mangano (2026); for bases $2^e$ the form of the statement follows via simulation.
For bases that are not powers of 2, no such result was found in the comparison.
For the waiting (`F3.q1wait`), the prior results (Theorems 11 and 12 there) are stronger for bases 2 and $2^e$.

**Orientation convention** (as in `RelRecognizedBy` and `F22a`): `R y x` in Lean is "$y \prec x$" in the written proof.

**Where this differs from the paper (before, after, reason)**:
* Padding: the paper pads with 0 (`encPair` of the accompanying paper). The strongest form `q1band_stmt` is written with **blank padding** (`encLowB` of
  `F22a`). A relation represented with 0-padding by a DFA with $N$ states is also represented with blank padding by a DFA with **the same type of states** that
  reads the blank as 0 (`F22a.boxOfZero`; `autoOn_of_autoOn0`), so for the same $N$ the blank-padded form is the stronger statement (whether the converse holds
  with the same $N$ was not checked). The paper's 0-padded form is `q1band0_stmt` (a corollary, `q1band0_of_q1band`). The constant $(4N)^r$ does not change.
* Range of the relation: the paper has "a relation on the positive integers". Recognition, transitivity and well-foundedness are assumed only on pairs of
  positive integers (`AutoOn`, `TransPos`, `WFPos` of `F22a`). The form on `ℕ` (the existing `RelRecognizedBy`, the type of `autoWF_window`) is
  `q1bandRec_stmt` (a corollary).
* Top of the band: the paper's $K + r + L - 1$ is written with natural-number subtraction as it is (no truncation, since $K \ge 1$).
* Corollary `F3.q1wait`: "$r_n \ge 1$" (the first component of `Fails`) and "$n < 2\ell_k(x)$" (the paper's "in particular") are added to the paper's conclusion.
  Both follow from the hypotheses and (a), hence equivalent to the paper's corollary (`q1wait0_iff_paper`). $n < 2\ell_k(x)$ is the paper's "in particular".
* The literal form of the restatement of the corollary (in the written proof: "every point of width at most $n$ descends") holds trivially for every transitive well-founded
  relation, because of the cycle $\{1, 2\}$. The Lean corollary is a contentful existence form (width greater than $n/2$ and at most $n$, orbit above $B$), and
  the corrected restatement follows from it.

This file has no `sorry` and adds no axioms.
-/
import CollatzProof.Buchi.R3.F22a.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.F3

open Collatz.Buchi Collatz.Buchi.R3.F22a

universe u

/-! ## Definitions -/

/-- $L := (4N)^r$ in the written proof ($c_k = 4$ in the improved form, for every base $k \ge 2$). -/
def Lq (N r : ℕ) : ℕ := (4 * N) ^ r

/-- The form of the conclusion in the written proof: $x$ has a failure of length $r$ (`F22a.Fails`: $r \ge 1$, $T^i(x) > B$ for $0 \le i \le r$,
$T^d(x) \not\prec x$ for $1 \le d \le r$), and $K \le \ell_k(T^i(x)) \le K + r + L - 1$ for $0 \le i \le r$. -/
def BandFail (k : ℕ) (R : ℕ → ℕ → Prop) (B K r L x : ℕ) : Prop :=
  Fails R B x r ∧ ∀ i, i ≤ r → K ≤ ell k (T^[i] x) ∧ ell k (T^[i] x) ≤ K + r + L - 1

/-- "$\mathrm{enc}_k(y, x) \in L(\mathcal A) \iff y \prec x$" in the written proof, with the 0-padded word (`encPair`), on pairs of positive integers. -/
def AutoOn0 {σ : Type*} (k : ℕ) (R : ℕ → ℕ → Prop) (N : DFA (ℕ × ℕ) σ) : Prop :=
  ∀ y x, 0 < y → 0 < x → (encPair k y x ∈ N.accepts ↔ R y x)

/-- $r_n := \max\{r \ge 0 \mid 4M^r \le n\}$ in the written proof ($M = 4N$ in `F3.q1wait`). `Nat.findGreatest` searches up to $n$
(for $M \ge 2$, $n \ge 4$ it agrees with the true maximum: `rW_spec`). -/
def rW (M n : ℕ) : ℕ := Nat.findGreatest (fun r => 4 * M ^ r ≤ n) n

/-- The form of the conclusion of the corollary: $n - r_n - M^{r_n} < \ell_k(x) \le n$, $n < 2\ell_k(x)$, and $x$ has a failure of length $r_n$. -/
def WaitConc (k : ℕ) (R : ℕ → ℕ → Prop) (B M n : ℕ) : Prop :=
  ∃ x, n - rW M n - M ^ rW M n < ell k x ∧ ell k x ≤ n ∧ n < 2 * ell k x ∧ Fails R B x (rW M n)

/-! ## Statements -/

/-- **Theorem `F3.q1band`** (proved in the written proof). The strongest form (blank padding). All assumptions: base $k \ge 2$ (every base, both
bases that are not powers of 2 and bases $2^e$). $R$ is represented on pairs of positive integers by a total DFA `A` with $N$ states (`N` = `Fintype.card σ`)
that **reads from the least significant digit**, with least-significant-digit alignment and blank padding (`encLowB`). $R$ is transitive and well-founded on the
positive integers (irreflexivity is not assumed). $B \ge 0$, $r \ge 1$, $K \ge \ell_k(B) + 1$. Conclusion: there is $x$ with a failure of length $r$ and, for
$0 \le i \le r$, $K \le \ell_k(T^i(x)) \le K + r + (4N)^r - 1$. The constant $(4N)^r$ depends only on $N, r$ (not on $k, B, K, R$).
Quantifier order: $\forall k, \mathcal A, R$; $\forall B, r, K$; $\exists x$. Transitivity and well-foundedness are used only in step 0 (the window theorem
`autoWF_window` of the accompanying paper). -/
def q1band_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (encLowB k) R A →
      TransPos R → WFPos R → ∀ (B r K : ℕ), 1 ≤ r → ell k B + 1 ≤ K →
        ∃ x, BandFail k R B K r (Lq (Fintype.card σ) r) x

/-- **Theorem `F3.q1band`**, in the 0-padded form as in the written proof (`encPair`, on pairs of positive integers). For the same $N$ it is weaker than `q1band_stmt`
(`q1band0_of_q1band`). -/
def q1band0_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, AutoOn0 k R N →
      TransPos R → WFPos R → ∀ (B r K : ℕ), 1 ≤ r → ell k B + 1 ≤ K →
        ∃ x, BandFail k R B K r (Lq (Fintype.card σ) r) x

/-- **Theorem `F3.q1band`**, in the form with the existing `RelRecognizedBy` (all pairs, including 0) and transitivity and `WellFounded R` on `ℕ`
(the hypothesis type of `autoWF_window`). -/
def q1bandRec_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ∀ (B r K : ℕ), 1 ≤ r → ell k B + 1 ≤ K →
        ∃ x, BandFail k R B K r (Lq (Fintype.card σ) r) x

/-- **Corollary `F3.q1wait`** (proved in the written proof). The blank-padded form. The assumptions are those of `F3.q1band` ($B \ge 0$).
$r_n := \max\{r \ge 0 \mid 4(4N)^r \le n\}$, $n_0 := \max(16N, 2\ell_k(B))$. Conclusion: for every $n \ge n_0$,
$n - r_n - (4N)^{r_n} < \ell_k(x) \le n$ (in particular $\ell_k(x) > n/2$), and $x$ has a failure of length $r_n$. -/
def q1wait_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (encLowB k) R A →
      TransPos R → WFPos R → ∀ (B n : ℕ), max (16 * Fintype.card σ) (2 * ell k B) ≤ n →
        WaitConc k R B (4 * Fintype.card σ) n

/-- The 0-padded form of corollary `F3.q1wait` (as in the written proof). -/
def q1wait0_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, AutoOn0 k R N →
      TransPos R → WFPos R → ∀ (B n : ℕ), max (16 * Fintype.card σ) (2 * ell k B) ≤ n →
        WaitConc k R B (4 * Fintype.card σ) n

/-- The `RelRecognizedBy` form of corollary `F3.q1wait`. -/
def q1waitRec_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ∀ (B n : ℕ),
        max (16 * Fintype.card σ) (2 * ell k B) ≤ n → WaitConc k R B (4 * Fintype.card σ) n

/-- **Restatement of corollary `F3.q1wait`** (the "restatement" in the written proof, in its corrected form):
if $c < 1/\ln(4N)$ (both logarithms natural), then for every sufficiently large $n$ there is a point $x$ of width greater than $n/2$ and at most $n$ whose orbit
stays above $B$ for $r$ steps (the second component of `Fails`) and does not descend for $r \ge c\ln n$ steps. That is,
no relation guarantees "for every sufficiently large $n$, every point of width greater than $n/2$ and at most $n$ whose orbit stays above $B$ descends within
$\lfloor c\ln n\rfloor$ steps". **Difference from the wording in the written proof**: the written proof's "every point of width at most $n$ descends within $c\log n$ steps"
includes $x = 1, 2$ ($T(1) = 2$, $T(2) = 1$), so it fails trivially for every transitive well-founded relation. Here it is written in a contentful
existence form (width $> n/2$, orbit above $B$). -/
def q1waitLog_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (encLowB k) R A →
      TransPos R → WFPos R → ∀ c : ℝ, c < 1 / Real.log (4 * Fintype.card σ) → ∀ B : ℕ,
        ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∃ x r : ℕ, ell k x ≤ n ∧ n < 2 * ell k x ∧
          c * Real.log n ≤ r ∧ Fails R B x r

/-- **The $x$ form of corollary `F3.q1wait`** (in the written proof: "a waiting of $c'\log\log x$ steps cannot be guaranteed pointwise"; the range of $c'$ and the base of the
logarithm are not in the written proof, and are supplied here as $c' < 1/\ln(4N)$ (natural logarithm)): for every $X$ there is $x \ge X$ whose orbit stays above $B$ for $r$
steps and does not descend for $r \ge c'\ln\ln x$ steps. -/
def q1waitLogLog_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (encLowB k) R A →
      TransPos R → WFPos R → ∀ c : ℝ, c < 1 / Real.log (4 * Fintype.card σ) → ∀ B X : ℕ,
        ∃ x r : ℕ, X ≤ x ∧ c * Real.log (Real.log x) ≤ r ∧ Fails R B x r

/-! ## Proofs of the corollaries (no `sorry`) -/

section Bridges

/-- `rW` is the true maximum ($M \ge 2$, $n \ge 4$). -/
lemma rW_spec {M n : ℕ} (hM : 2 ≤ M) (hn : 4 ≤ n) :
    4 * M ^ rW M n ≤ n ∧ ∀ r, 4 * M ^ r ≤ n → r ≤ rW M n := by
  refine ⟨Nat.findGreatest_spec (P := fun r => 4 * M ^ r ≤ n) (m := 0) (Nat.zero_le _) (by simpa using hn),
    fun r hr => Nat.le_findGreatest ?_ hr⟩
  have h1 : r < M ^ r := Nat.lt_pow_self (by omega)
  omega

/-- If represented with 0-padding on positive pairs, then also with blank padding there, by a DFA with the same state type that reads the blank as 0. -/
lemma autoOn_of_autoOn0 {σ : Type*} {k : ℕ} {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}
    (h : AutoOn0 k R N) : AutoOn (encLowB k) R (boxOfZero N) := by
  intro y x hy hx
  rw [← h y x hy hx, DFA.mem_accepts, DFA.mem_accepts]
  unfold DFA.eval
  rw [evalFrom_boxOfZero, encLowB_blank0]
  rfl

lemma autoOn0_of_rec {σ : Type*} {k : ℕ} {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}
    (h : RelRecognizedBy k R N) : AutoOn0 k R N :=
  fun y x _ _ => h y x

lemma q1band0_of_q1band : q1band_stmt.{u} → q1band0_stmt.{u} :=
  fun h _ _ _ hk _ _ hN ht hw B r K hr hK => h hk (autoOn_of_autoOn0 hN) ht hw B r K hr hK

lemma q1bandRec_of_q1band0 : q1band0_stmt.{u} → q1bandRec_stmt.{u} :=
  fun h _ _ _ hk _ _ hN ht hw B r K hr hK =>
    h hk (autoOn0_of_rec hN) (transPos_of_trans ht) (wfPos_of_wf hw) B r K hr hK

lemma q1wait0_of_q1wait : q1wait_stmt.{u} → q1wait0_stmt.{u} :=
  fun h _ _ _ hk _ _ hN ht hw B n hn => h hk (autoOn_of_autoOn0 hN) ht hw B n hn

lemma q1waitRec_of_q1wait0 : q1wait0_stmt.{u} → q1waitRec_stmt.{u} :=
  fun h _ _ _ hk _ _ hN ht hw B n hn =>
    h hk (autoOn0_of_rec hN) (transPos_of_trans ht) (wfPos_of_wf hw) B n hn

end Bridges

end Collatz.Buchi.R3.F3
