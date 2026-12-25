/-
Definitions shared by the implementation modules of `R3/F22a` (`F22a.tw`, `F22a.pw`, `F22a.lw`, `F22a.lwp`); no `sorry`.
The implementations `U_*.lean` of the modules import this file.
The notation follows the written proof of theorem `F22a.tw`.
-/
import CollatzProof.Buchi.R3.F22a.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.F22a

open Collatz.Buchi

/-- The set $\mathcal E_W := \{Hk^W - 1 : H \ge 1\}$ of the written proof (the positive integers whose lowest $W$ digits are all $k - 1$).
Written as $x > 0$ and $k^W \mid x + 1$ (since $x + 1 \ge 1$, $H := (x+1)/k^W \ge 1$). -/
def EW (k W : ℕ) : Set ℕ := {x | 0 < x ∧ k ^ W ∣ x + 1}

/-- The written proof's "$x$ has an exclusion": there is no positive $y$ with $\ell(y) \ge \ell(x) + q$ and $y \equiv -1 \pmod{k^q}$
such that $R(x, y)$ (in Lean, `R y x`). -/
def Excl (k q : ℕ) (R : ℕ → ℕ → Prop) (x : ℕ) : Prop :=
  ∀ y, 0 < y → ell k x + q ≤ ell k y → k ^ q ∣ y + 1 → ¬ R y x

/-- Head pairs read from the top: `ωs` are the top digits of `y`, `xs` the digits of `x` (both from the most significant). The existing `TopShort.headW k ωL x`
equals `headPairs ωL.reverse (TopShort.digUp k x)` by definition. -/
def headPairs (ωs xs : List ℕ) : List (Option ℕ × Option ℕ) :=
  (List.zip ωs xs).map (fun ab => (some ab.1, some ab.2))

/-- The subset $S_L$ of the written proof (`xs` = $x_1 \cdots x_L$, from the most significant digit): the set of states reachable after reading `xs` while guessing
the top $L$ digits of `y` (an arbitrary digit string with nonzero leading digit). Equal to $S_L$ in the written proof's $S_1 = \{\delta(q_0, (x_1, d)) : 1 \le d \le k-1\}$,
$S_{i+1} = \{\delta(\sigma, (x_{i+1}, d)) : \sigma \in S_i,\ d \in \Sigma\}$ (the order of the tracks is (`y`, `x`)). -/
def SreachL {σ : Type*} (A : DFA (Option ℕ × Option ℕ) σ) (k : ℕ) (xs : List ℕ) : Set σ :=
  {s | ∃ ωs : List ℕ, ωs.length = xs.length ∧ TopShort.Dig k ωs ∧ (∀ h : ωs ≠ [], ωs.head h ≠ 0) ∧
    A.evalFrom A.start (headPairs ωs xs) = s}

lemma headW_eq_headPairs (k : ℕ) (ωL : List ℕ) (x : ℕ) :
    TopShort.headW k ωL x = headPairs ωL.reverse (TopShort.digUp k x) := rfl

end Collatz.Buchi.R3.F22a
