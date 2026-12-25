import CollatzProof.Buchi.R3.F28b.Statements

/-!
# Auxiliary definitions for the proof of the method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`)

They do not appear in the statements `Statements.lean`, but several modules (Timing, Params, AltChainL) share them, so they are placed here once
(redefining them in each module could let the bodies diverge between implementations).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

/-- The sum of the block lengths $J_k := \sum_{i<k}s_i$ (`Jsum q k` is $Q_k$ in the written proof). -/
def Jsum (s : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, s i

/-- The word $P := 0^{s_0-q_0}1^{q_0}\,0^{s_1-q_1}1^{q_1}\cdots0^{s_{t-1}-q_{t-1}}1^{q_{t-1}}$: position $i$ is 1 (`true`) if it lies in the last $q_k$ letters
of a block $k < t$ ($[J_k + s_k - q_k, J_{k+1})$). `s k - q k` is natural-number subtraction and truncates to 0 when
$s_k < q_k$. In the written proof $s_k \ge q_k$ (condition (2)), so the users carry $s_k \ge q_k$ along. -/
def blockWord (q s : ℕ → ℕ) (t i : ℕ) : Bool :=
  decide (∃ k ∈ Finset.range t, Jsum s k + (s k - q k) ≤ i ∧ i < Jsum s (k + 1))

/-- $R_k := 3^{Q_k}/2^{J_k}$. -/
noncomputable def Rk (q s : ℕ → ℕ) (k : ℕ) : ℝ := (3 : ℝ) ^ Jsum q k / (2 : ℝ) ^ Jsum s k

end Collatz.Buchi.R3.F28b
