/-
Definitions shared by the implementation modules of `R3/F8a` (`F8a.topband`); no `sorry`. The notation follows the written proof of theorem `F8a.topband`.
-/
import CollatzProof.Buchi.R3.F8a.Statements
import CollatzProof.Buchi.R3.F3.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.F8a

open Collatz.Buchi Collatz.Buchi.R3.F22a Collatz.Buchi.R3.F3

/-- The written proof's $\mathrm{Hi}_t(\lambda) = \lfloor o_t/k^{c_t(\lambda)}\rfloor$, $c_t(\lambda) = \ell_t - \lambda$ (the top $\lambda$ digits). -/
def HiT (k l n : ℕ) : ℕ := n / k ^ (ell k n - l)

/-- The written proof's $\mathrm{Lo}_t(\lambda) = o_t \bmod k^{c_t(\lambda)}$. -/
def LoT (k l n : ℕ) : ℕ := n % k ^ (ell k n - l)

/-- The number with the digits at the positions $[\lambda_1, \lambda_2)$ from the top removed (the written proof's $o'_t = \mathrm{Hi}_t(\lambda_1)k^{c_t(\lambda_2)} + \mathrm{Lo}_t(\lambda_2)$).
The same as the cut `F3.sp` at the positions $[\ell - \lambda_2, \ell - \lambda_1)$ from the bottom. -/
def spT (k l1 l2 n : ℕ) : ℕ := sp k (ell k n - l2) (ell k n - l1) n

/-- The written proof's $\varepsilon_t + 1$ ($\varepsilon_t = \ell_{t+1} - \ell_t \in \{-1, 0, 1\}$) as a natural number: $\ell_k(T(y)) + 1 - \ell_k(y)$. -/
def dlt (k y : ℕ) : ℕ := ell k (T y) + 1 - ell k y

/-- The integer $k\eta_t(\lambda)$, where $\eta_t(\lambda)$ is from the lemma of module `U_ETA` in the written proof: $k\eta_t(\lambda) = 2k^{\varepsilon_t+1}\mathrm{Hi}_{t+1}(\lambda) - a_tk\,\mathrm{Hi}_t(\lambda)$
(when $\varepsilon_t = -1$, $\eta_t \in (1/k)\mathbb Z$, so it is multiplied by $k$ to make it an integer; multiplication by $k$ is injective, so the agreement of symbols is the same). -/
def Veta (k l y : ℕ) : ℤ :=
  2 * (k : ℤ) ^ dlt k y * (HiT k l (T y) : ℤ) - (aT y : ℤ) * (k : ℤ) * (HiT k l y : ℤ)

/-- The set of values in the lemma of module `U_ETA` in the written proof (times $k$): $\{-1, \dots, k-1\}$ for $\varepsilon = -1$, $k\{-1, \dots, 2\}$ for $\varepsilon = 0$,
$k\{-2k+1, \dots, 2\}$ for $\varepsilon = 1$. Each has at most $2k + 2$ elements. -/
def Seta (k δ : ℕ) : Finset ℤ :=
  if δ = 0 then Finset.Icc (-1) ((k : ℤ) - 1)
  else if δ = 1 then (Finset.Icc (-1 : ℤ) 2).image (fun j => (k : ℤ) * j)
  else (Finset.Icc (-2 * (k : ℤ) + 1) 2).image (fun j => (k : ℤ) * j)

end Collatz.Buchi.R3.F8a
