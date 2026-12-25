import CollatzProof.Buchi.R3.Q5UB.Statements
import CollatzProof.Buchi.R3.Q5ORD.Main
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix.Normed

/-!
# Shared definitions of `R3/Q5UB` (`Q5UB.q5ub`, `Q5UB.q5usual`, the example $f$)

Definitions shared by the proof modules. The definitions of the statements are in `Statements.lean`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal Topology


/-- A sequence of length `n` (vertices `w 0, …, w n`) that is a walk of $\Gamma(g)$. -/
def IsWalkF {M : ℕ} (g : FMap M) (n : ℕ) (w : Fin (n + 1) → Fin M) : Prop :=
  ∀ j : Fin n, g.Edge (w j.castSucc) (w j.succ)

/-- The weight $\prod_{j<n}(A_{w_j}/2)^\beta$ of a walk. -/
noncomputable def wtW {M : ℕ} (g : FMap M) (β : ℝ) (n : ℕ) (w : Fin (n + 1) → Fin M) : ℝ :=
  ∏ j : Fin n, ((g.coefA (w j.castSucc) : ℝ) / 2) ^ β

/-- The product of the multipliers of a walk, $r_n(w) = \prod_{j<n}(A_{w_j}/2)$ (real). -/
noncomputable def rWr {M : ℕ} (g : FMap M) (n : ℕ) (w : Fin (n + 1) → Fin M) : ℝ :=
  ∏ j : Fin n, ((g.coefA (w j.castSucc) : ℝ) / 2)

/-- The sequence of classes of an orbit, $(g^t(z) \bmod M)_{t \le n}$. -/
def orbW {M : ℕ} (g : FMap M) (n z : ℕ) : Fin (n + 1) → Fin M :=
  fun t => g.cls (g.step^[(t : ℕ)] z)

/-- The set of falling seeds (exactly the set counted by `Q5ORD.Fcount`). -/
def FallSet {M : ℕ} (g : FMap M) (R : ℕ → ℕ → Prop) (B n : ℕ) : Set ℕ :=
  {x : ℕ | B < x ∧ R3.H2.bitLen x = n ∧
    ∀ t, 1 ≤ t → t ≤ n → B < g.step^[t] x ∧ ¬ R (g.step^[t] x) x}

theorem fcount_eq {M : ℕ} (g : FMap M) (R : ℕ → ℕ → Prop) (B n : ℕ) :
    Fcount g R B n = (FallSet g R B n).encard := rfl

end Collatz.Buchi.R3.Q5UB
