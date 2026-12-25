import CollatzProof.Buchi.R3.H4.Statements

/-!
# Statements of the example $\prec_\Psi$ for `H4.densSUp_stmt`

The order $\prec_\Psi$ and the facts (a), (b), (c) below follow the written proof.

* $P(n)$: the number obtained from the base-3 digit sequence of $n$ by removing the trailing run of 2s (on the least significant side) ($0$ if $n = 2\cdots2$).
  `Nat.digits` lists from the least significant digit, so the trailing run of 2s is the **leading** run of 2s of `Nat.digits 3 n`, and
  `psiP n = ofDigits 3 ((digits 3 n).dropWhile (· = 2))`. The arithmetic form
  $P(n) = (n+1)/3^{v_3(n+1)} - 1$ ($P(n) + 1 = \Psi(n)$ is the part of $n + 1$ coprime to 3) is
  proved as `psiP_eq_arith` in `Main.lean`.
* $y \prec_\Psi x :\iff P(y) < P(x)$ (`psiRel y x`; `R y x` means `y ≺ x`).
* The three facts of the written proof: (a) automatic in base 3 with most-significant-digit alignment (`TopShort.encTop`, `TopShort.RelRecognizedTop`)
  (`psi_recognized_stmt`). (b) Transitive and well-founded (`psi_trans_stmt`, `psi_wf_stmt`).
  (c) The set of failures $E_{\prec_\Psi}$ (`H4.EPrec`: $n > 2$ with $T(n) \not\prec_\Psi n$; $T$ is `Collatz.Buchi.T`) is
  exactly $\{n > 2 \mid n \equiv 2 \pmod 6\}$ (`psi_eprec_stmt`; the same as "$n$ is even and $n \equiv 2 \pmod 3$" in the written proof).
* Role: replacing "upper density 0" in the theorem `H4.densSUp_stmt` (exceptional sets of upper density 0) by "upper density at most $p/q$"
  ($q \le 6p$, in particular $1/6$) makes it false (`densSUp_le_stmt`).

Change of formulation from the written proof: there the automaticity is "a deterministic machine with 10 states", but the statement does not claim
the number of states. The state type is `Type` (universe 0).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.PsiEx

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H4

/-- $P(n)$: the number obtained from the base-3 digit sequence by removing the trailing run of 2s (on the least significant side). -/
def psiP (n : ℕ) : ℕ := Nat.ofDigits 3 ((Nat.digits 3 n).dropWhile (fun d => decide (d = 2)))

/-- $y \prec_\Psi x :\iff P(y) < P(x)$. -/
def psiRel (y x : ℕ) : Prop := psiP y < psiP x

/-- (a) Recognized by a deterministic finite automaton in base 3 with most-significant-digit alignment (the number of states is not claimed). -/
def psi_recognized_stmt : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (A : DFA (Option ℕ × Option ℕ) σ), RelRecognizedTop 3 psiRel A

/-- (b) Transitive. -/
def psi_trans_stmt : Prop := ∀ x y z, psiRel x y → psiRel y z → psiRel x z

/-- (b) Well-founded. -/
def psi_wf_stmt : Prop := WellFounded psiRel

/-- (c) The set of failures is exactly $\{n > 2 \mid n \equiv 2 \pmod 6\}$. -/
def psi_eprec_stmt : Prop := ∀ n, n ∈ EPrec psiRel ↔ 2 < n ∧ n % 6 = 2

/-- Summary: (a)(b)(c) and the descent (D) outside the exceptional set $\{n \mid n \equiv 2 \pmod 6\}$. -/
def psi_example_stmt : Prop :=
  psi_recognized_stmt ∧ psi_trans_stmt ∧ psi_wf_stmt ∧ psi_eprec_stmt ∧
    DescOff psiRel {n | n % 6 = 2}

/-! ## The version of `H4.densSUp_stmt` with upper density at most `p/q` (a statement that is false) -/

/-- **Upper density at most `p/q`**: for every `m ≥ 1`, from some `X0` on, `m q · #(S ∩ [0,X)) ≤ (m p + 1) X`
($\#(S\cap[0,X))/X \le p/q + 1/(mq)$, that is, $\limsup \le p/q$). With `p = 0`, `q = 1` it is `UDZero`
(`udle_zero_one_iff` in `Main.lean`). -/
def UDLe (S : Set ℕ) (p q : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ X0 : ℕ, ∀ X, X0 ≤ X → m * q * cnt S X ≤ (m * p + 1) * X

/-- The statement `H4.densSUp_stmt` with the hypothesis "upper density 0" (`UDZero E`) replaced by "upper density at most `p/q`" (`UDLe E p q`).
The state type is `Type`. For `p = 0`, `q = 1` it is equivalent to `densSUp_stmt.{0}` (`densSUp_le_zero_iff` in
`Main.lean`). -/
def densSUp_le_stmt (p q : ℕ) : Prop :=
  ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ E : Set ℕ, UDLe E p q → ¬ DescOff R E

end Collatz.Buchi.R3.PsiEx
