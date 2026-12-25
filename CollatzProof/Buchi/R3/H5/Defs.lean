/-
Shared definitions for H5 (`H5.cnt`, `H5.opt*`) (no `sorry`).
The implementation files `U_*.lean` of the modules import this file.
Notation follows the written proof.
-/
import CollatzProof.Buchi.R3.H5.Statements
import CollatzProof.Buchi.TopShort
import Mathlib.Data.List.Infix

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi Collatz.Buchi.TopShort

/-! ## Orbits (`U_U0`) -/

/-- $S_t(y)$ of the written proof: the number of odd numbers among $y, T(y), \dots, T^{t-1}(y)$. -/
def sig (t y : ℕ) : ℕ := ((Finset.range t).filter (fun i => T^[i] y % 2 = 1)).card

/-- The parity word of length `j` (from time 0). `true` means odd. -/
def pwL (j y : ℕ) : List Bool := (List.range j).map (fun i => decide (T^[i] y % 2 = 1))

/-- $\ell_k(x)$ of the written proof (the number of base-$k$ digits). -/
def ell (k x : ℕ) : ℕ := (Nat.digits k x).length

/-- The `DecidablePred` instance for `FailsTest` (`R = (· < ·)`; used for small examples checked with `decide` and for the counting in `U_U6`). -/
instance (k B n : ℕ) : DecidablePred (FailsTest k B (· < ·) n) := by
  intro z; unfold FailsTest; infer_instance

/-! ## Automaton types, factors and windows (`U_U1a`, `U_U1b`, `U_U3`) -/

section Auto

variable {τ : Type*}

/-- The word is canonical (empty, or its last letter is not 0). -/
def Canon (w : List ℕ) : Prop := ∀ d, w.getLast? = some d → d ≠ 0

/-- The type $\mu(w)$: the pairs of states reachable by reading, on the lower side (the `y` of `R y x`, the first component of the pair word), any digit sequence, and, on the `x` side (second component),
the word `w`. -/
def typ (N : DFA (ℕ × ℕ) τ) (k : ℕ) (w : List ℕ) : Set (τ × τ) :=
  {p | ∃ α : List ℕ, α.length = w.length ∧ Dig k α ∧ N.evalFrom p.1 (List.zip α w) = p.2}

end Auto

/-- Factor ($w = \alpha u \beta$). -/
abbrev HasFactor (u w : List ℕ) : Prop := u <:+: w

/-- $\mathcal F_u$: the positive integers whose digit sequence has $u$ as a factor. -/
def Fu (k : ℕ) (u : List ℕ) : Set ℕ := {y | 1 ≤ y ∧ HasFactor u (Nat.digits k y)}

/-- The sequence of the lowest `w` digits (padded with 0 at the top). Also used for $\mathrm{pad}_w$ of the written proof (if `ω < k^w`, then
`Nat.ofDigits k (wd k w ω) = ω`). -/
def wd (k w ω : ℕ) : List ℕ := (List.range w).map (fun i => ω / k ^ i % k)

/-- $\Omega_w$: the words of length `w` that do not have `u` as a factor (represented by their values). -/
def avoidSet (k w : ℕ) (u : List ℕ) : Finset ℕ :=
  (Finset.range (k ^ w)).filter (fun ω => ¬ HasFactor u (wd k w ω))

/-- $\varrho = 1 - k^{-\lambda}$ of the written proof (a rational number). -/
def rhoQ (k lam : ℕ) : ℚ := 1 - 1 / (k : ℚ) ^ lam

/-! ## The balance lemma (`bal_card`, `bal_gain`; module `U_U2`) -/

/-- The number $p_i(w)$ of 1s among the first `i` letters. -/
def pre (w : List Bool) (i : ℕ) : ℕ := (w.take i).count true

/-- $\mathcal W_M$ of the written proof. -/
def Wset (M : ℕ) : Finset (List Bool) :=
  ((Finset.univ : Finset (Fin M → Bool)).image (fun f => List.ofFn f)).filter
    (fun w => w.count true = kn M ∧ ∀ i, i ≤ M → i * kn M ≤ M * pre w i)

/-! ## Family (output of `U_U5c`, input of `U_U4`) -/

/-- Output of steps 1–5: for each width $N$, a family of points that do not descend at the times $[t_0, N + b_0 + 2t_0]$ ($\{x_p\}$ of the written proof). -/
def FamilyProp (k B : ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∃ t0 b0 d0 N0 : ℕ, 1 ≤ t0 ∧ ∀ Nw, N0 ≤ Nw → ∃ Xs : Finset ℕ,
    (∀ x ∈ Xs, Nw + 1 ≤ ell k x ∧ ell k x ≤ Nw + b0 ∧ (∀ t, t ≤ Nw + b0 + 2 * t0 → B < T^[t] x) ∧
      ∀ t, t0 ≤ t → t ≤ Nw + b0 + 2 * t0 → ¬ R (T^[t] x) x) ∧
    (k / 2) ^ Nw * Nw.choose (kn Nw) ≤ Nw ^ d0 * Xs.card

end Collatz.Buchi.R3.H5
