/-
Shared definitions for LEXMAX, `LexMax.window_lb` and `LexMax.aff_lb*` (no `sorry`).
The namespace is `Collatz.Buchi.R3.LexMax`. `CollatzProof.M1.Defs` is not imported (confusion with `Collatz.T` is confined to the module `U_B1b`).
-/
import CollatzProof.Buchi.R3.LexMax.Statements
import CollatzProof.Buchi.R3.F34.Order

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-- The parity word of length `n` of the residue `r`. -/
def parW (r n : ℕ) : Fin n → Bool := fun i => decide (Collatz.Buchi.T^[(i : ℕ)] r % 2 = 1)

/-- A pair word with digits 0 and 1. -/
def BitWord (w : List (ℕ × ℕ)) : Prop := ∀ p ∈ w, p.1 < 2 ∧ p.2 < 2

def val1 (w : List (ℕ × ℕ)) : ℕ := Nat.ofDigits 2 (w.map Prod.fst)

def val2 (w : List (ℕ × ℕ)) : ℕ := Nat.ofDigits 2 (w.map Prod.snd)

/-- Recognition by values: for every pair word with digits 0 and 1, acceptance is equivalent to `R (value 1) (value 2)` (including closure under padding). -/
def ValRecognizedBy {τ : Type*} (R : ℕ → ℕ → Prop) (M : DFA (ℕ × ℕ) τ) : Prop :=
  ∀ w, BitWord w → (w ∈ M.accepts ↔ R (val1 w) (val2 w))

/-- Truncates ⌈z/2⌉ to `[-W, W]`. -/
def clampHalf (W : ℕ) (z : ℤ) : Set.Icc (-(W : ℤ)) W :=
  ⟨max (-(W : ℤ)) (min (W : ℤ) ((z + 1) / 2)), by constructor <;> omega⟩

/-- The stage-2 machine: state `t` means "for the remainder `(Y, X)`, `A Y - B X < t`". Transition `t ↦ ⌈(t - Aη + Bξ)/2⌉` (truncated), acceptance `0 < t`. -/
def carryDFA (A B W : ℕ) : DFA (ℕ × ℕ) (Set.Icc (-(W : ℤ)) W) where
  step t p := clampHalf W ((t : ℤ) - A * p.1 + B * p.2)
  start := clampHalf W 0
  accept := {t | 0 < (t : ℤ)}

/-- States of the two-stage machine (stage 1: the two values of a prefix of length `i < m`; stage 2: index `ι`, threshold in `[-W, W]`). Also used by `SRUp`. -/
abbrev TwoStageState (m W : ℕ) (ι : Type) : Type :=
  (Σ i : Fin m, Fin (2 ^ (i : ℕ)) × Fin (2 ^ (i : ℕ))) ⊕ (ι × Set.Icc (-(W : ℤ)) W)

/-- The width of stage 2, $W = 3^m + 2^m$. -/
def Wm (m : ℕ) : ℕ := 3 ^ m + 2 ^ m

/-- The normalized coefficient (`r` is the class of `y`, `s` the class of `x`). -/
def normA (m r s : ℕ) : ℕ :=
  3 ^ (oddCnt r (jstar r m) - oddCnt s (jstar s m)) * 2 ^ (jstar s m - jstar r m)

def normB (m r s : ℕ) : ℕ :=
  3 ^ (oddCnt s (jstar s m) - oddCnt r (jstar r m)) * 2 ^ (jstar r m - jstar s m)

/-- $g = 3^{\min(a_y,a_x)}2^{m - \max(j_x,j_y)}$. -/
def normG (m r s : ℕ) : ℕ :=
  3 ^ min (oddCnt r (jstar r m)) (oddCnt s (jstar s m)) * 2 ^ (m - max (jstar r m) (jstar s m))

/-- The threshold $t_0 = \lceil (T^{j_x}s - T^{j_y}r + [j_y < j_x])/g\rceil$. -/
def thr0 (m r s : ℕ) : ℤ :=
  -((-(((Collatz.Buchi.T^[jstar s m] s : ℕ) : ℤ) - ((Collatz.Buchi.T^[jstar r m] r : ℕ) : ℤ) +
      (if jstar r m < jstar s m then 1 else 0))) / (normG m r s : ℤ))

/-- The index of stage 2 ($(j_x - j_y + m,\ a_y - a_x + m)$). -/
def normIdx (m r s : ℕ) : ℕ × ℕ :=
  (jstar s m + m - jstar r m, oddCnt r (jstar r m) + m - oddCnt s (jstar s m))

/-- Recovers the coefficient from the index (`normA` and `normB` depend only on the index). -/
def idxA (m : ℕ) (p : ℕ × ℕ) : ℕ := 3 ^ (p.2 - m) * 2 ^ (p.1 - m)

def idxB (m : ℕ) (p : ℕ × ℕ) : ℕ := 3 ^ (m - p.2) * 2 ^ (m - p.1)

/-- The state type of the machine of LEXMAX (the two-stage machine with index `Fin (2m+1) × Fin (2m+1)`). -/
abbrev LexState (m : ℕ) : Type := TwoStageState m (Wm m) (Fin (2 * m + 1) × Fin (2 * m + 1))

/-- The residue version of $\Lambda_n$. -/
def LamRes (n u : ℕ) : Prop := ∀ i, i < n → 3 ^ oddCnt u i * 2 ^ n < 3 ^ oddCnt u n * 2 ^ i

/-- The edge weights $\log 1.5$ (odd) and $-\log 2$ (even). -/
noncomputable def wt (u : ℕ) : ℝ := if u % 2 = 1 then Real.log (3 / 2) else -Real.log 2

/-- The low word of length `L` (`r, s < 2^L`). -/
def lowWord (L r s : ℕ) : List (ℕ × ℕ) :=
  List.zip (padTo L (Nat.digits 2 r)) (padTo L (Nat.digits 2 s))

end Collatz.Buchi.R3.LexMax
