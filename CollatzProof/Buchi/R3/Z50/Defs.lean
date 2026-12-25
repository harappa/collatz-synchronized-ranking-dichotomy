import CollatzProof.Buchi.R3.Z50.Statements

/-!
# Auxiliary definitions used on the route of the proofs of `R3/Z50` (`Z50.claimA_stmt` and `Z50.claimB_stmt`)

Only the definitions needed for the types of the lemmas shared between the modules, which do not appear in the statements `Statements.lean`, are here (no proofs). Each is a transcription
of the notation of the written proof and introduces no further mathematical object.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z50

open Collatz.Buchi

/-- A tuple of counts (or weights) of windows of length 1, written with the value `x0` at `0` and the value `x1` at `1` (`u 0` is the letter of the window). -/
def vec1 {α : Type} (x0 x1 : α) : (Fin 1 → Bool) → α := fun u => if u 0 then x1 else x0

/-- A tuple of counts (or weights) of windows of length 2, written with the values at the windows `00`, `01`, `10`, `11` (`u 0` is the left letter, `u 1` the right letter).
The order $(\mu(00), \mu(01), \mu(10), \mu(11))$ of the written proof. -/
def vec2 {α : Type} (x00 x01 x10 x11 : α) : (Fin 2 → Bool) → α :=
  fun u => if u 0 then (if u 1 then x11 else x10) else (if u 1 then x01 else x00)

/-- The indicator of the window $1^b$ (the $e_{1^b}$ of the pumping lemma for $c_b$). -/
def onesI (b : ℕ) : (Fin b → Bool) → ℕ := fun u => if u = (fun _ => true) then 1 else 0

/-- The normalization $c \mapsto c / \sum_v c(v)$ (the $\mathrm{normalize}$ of the written proof). If the sum is 0, it is the zero tuple by the convention of Lean.
`mu b n = nrm (cnt b n)` (`mu_eq_nrm` of the module `U_BASES`). -/
noncomputable def nrm {ι : Type} [Fintype ι] (c : ι → ℝ) : ι → ℝ := fun u => c u / ∑ v, c v

/-- The point $\mathrm{nor}(x, y, z) = (x, y, y, z)/(x + 2y + z)$ of $M_2$ in the written proof (coordinates $00, 01, 10, 11$). -/
noncomputable def nor2 (x y z : ℝ) : (Fin 2 → Bool) → ℝ := nrm (vec2 x y y z)

/-- The point $\mathrm{nor}(x, z) = (x, z)/(x + z)$ for $b = 1$ (coordinates $0, 1$). -/
noncomputable def nor1 (x z : ℝ) : (Fin 1 → Bool) → ℝ := nrm (vec1 x z)

/-- The value of the word $1^A(01)^B$ (the $\mathrm{bin}^{-1}(1^A(01)^B)$ of the first step and the $\mathrm{bin}^{-1}(1^{c+1}(01)^t)$ of the second step of `Z50.claimB_stmt` in the written proof).
By induction on $B$, $\mathrm{altN}\,A\,0 = 2^A - 1$ and $\mathrm{altN}\,A\,(B+1) = 4\,\mathrm{altN}\,A\,B + 1$ (appending $01$ to the word).
The closed form is $(2^A - 1)4^B + (4^B - 1)/3$. -/
def altN (A : ℕ) : ℕ → ℕ
  | 0 => 2 ^ A - 1
  | B + 1 => 4 * altN A B + 1

/-- The word $(01)^B$. -/
def altW (B : ℕ) : List Bool := (List.replicate B [false, true]).flatten

end Collatz.Buchi.R3.Z50
