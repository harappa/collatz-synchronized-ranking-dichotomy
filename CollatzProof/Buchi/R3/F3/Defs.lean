/-
Definitions shared by the implementation modules of theorem `F3.q1band` and corollary `F3.q1wait` (no `sorry`).
`sp` and `encG` are also used for the leading-digit version (`F8a.topband`).
-/
import CollatzProof.Buchi.R3.F3.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.F3

open Collatz.Buchi Collatz.Buchi.R3.F22a

/-- The number with digits $i, \dots, j-1$ (counted from the bottom) removed: $\lfloor n/k^j\rfloor k^i + (n \bmod k^i)$ ($\mathrm{sp}$ of step 3 in the written proof). -/
def sp (k i j n : ℕ) : ℕ := n / k ^ j * k ^ i + n % k ^ i

/-- The general form of the pair word of two bands: pad the shorter one with blanks (`none`) and pair them. `encLowB` (bands from the low end) and
`TopShort.encTop` (bands from the top) are this applied to the digit lists of the bands (`rfl`). -/
def encG (u v : List ℕ) : List (Option ℕ × Option ℕ) :=
  List.zip (u.map some ++ List.replicate (max u.length v.length - u.length) none)
    (v.map some ++ List.replicate (max u.length v.length - v.length) none)

theorem encLowB_eq_encG (k y x : ℕ) : encLowB k y x = encG (Nat.digits k y) (Nat.digits k x) := rfl

theorem encTop_eq_encG (k y x : ℕ) :
    TopShort.encTop k y x = encG (TopShort.digUp k y) (TopShort.digUp k x) := rfl

/-- $a_t = 1 + 2b_t$, $b_t = o_t \bmod 2$ in the written proof. -/
def aT (y : ℕ) : ℕ := 1 + 2 * (y % 2)

/-- $D^t_i = 2\lfloor o_{t+1}/k^i\rfloor - a_t\lfloor o_t/k^i\rfloor$ in the written proof (`y` $= o_t$, `z` $= o_{t+1}$). -/
def Dl (k i y z : ℕ) : ℤ := 2 * ((z / k ^ i : ℕ) : ℤ) - (aT y : ℤ) * ((y / k ^ i : ℕ) : ℤ)

end Collatz.Buchi.R3.F3
