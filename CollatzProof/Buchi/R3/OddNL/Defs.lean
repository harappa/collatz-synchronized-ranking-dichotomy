/-
Shared definitions (no `sorry`) for `OddNL.oddNL` and `OddNL.coverL`.
-/
import CollatzProof.Buchi.R3.OddNL.Statements
import CollatzProof.Buchi.R3.H5.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.OddNL

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

/-! ## Definitions -/

/-- The product $F$ of the written proof (stage 2 of its proof): $\prod_{i<n}\lvert\cos(\pi hU^i/q)\rvert$. -/
noncomputable def cosF (U q n h : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, |Real.cos (Real.pi * h * (U : ℝ) ^ i / q)|

/-- $\Sigma(M) = \sum_{r=1}^{q-1}\prod_{i<M}\lvert\cos(\pi U^ir/q)\rvert$ of the written proof (stage 1). -/
noncomputable def cosSum (U q M : ℕ) : ℝ := ∑ h ∈ Finset.Ioo 0 q, cosF U q M h

/-- Whether a transition is counted (stage 3): 0 if "$\xi_i = \xi_{i+1} \in \{0, U-1\}$", and 1 otherwise. -/
def trU (U a b : ℕ) : ℕ := if a = b ∧ (a = 0 ∨ a = U - 1) then 0 else 1

/-- $A$ of the written proof: the number of counted transitions of a list of $n$ base-$U$ digits ($\xi_1, \dots, \xi_n$ from the top, value `D < U^n`).
The lowest digit `D % U` is $\xi_n$, and `D / U` is $\xi_1\cdots\xi_{n-1}$. -/
def Acnt (U : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, D => Acnt U (n + 1) (D / U) + trU U (D / U % U) (D % U)

/-- The word $w_S$ made of $M$ copies of two words of the same type (proof of `OddNL.oddNL`, stage 2): block $j$ is $\alpha_1$ if $j \in S$ and $\alpha_0$ otherwise. -/
def wS (α0 α1 : List ℕ) (M : ℕ) (S : Finset ℕ) : List ℕ :=
  (List.range M).flatMap (fun j => if j ∈ S then α1 else α0)

end Collatz.Buchi.R3.OddNL
