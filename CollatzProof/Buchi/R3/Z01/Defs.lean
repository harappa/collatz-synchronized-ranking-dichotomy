/-
Shared definitions for `Z01L_stmt`, `Z01M_stmt`, `Z02L_stmt`, `countMon_stmt` and the corollary `Z01I1_stmt` (the common definitions, `MDefs`, the definitions of `WAut`, and a copy of `expandAut`; no `sorry`).
-/
import CollatzProof.Buchi.R3.Z01.Statements
import CollatzProof.Buchi.R3.F12.F0C

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

/-! ## Common definitions (placed in `Defs.lean`) -/

section Defs
variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

/-- The denominator is odd (an element of $\mathbb Q_{(2)}$). -/
def OddDen (z : ℚ) : Prop := z.den % 2 = 1

/-- The lowest binary digit (for odd denominators, the parity of the reduced numerator). -/
def par (z : ℚ) : ℚ := if z.num % 2 = 0 then 0 else 1

/-- $\sigma(z) = (z - (z \bmod 2))/2$ of the written proof. -/
def sig (z : ℚ) : ℚ := (z - par z) / 2

/-- The digits of the binary expansion (from the bottom). -/
def dig (z : ℚ) (i : ℕ) : Bool := decide ((sig^[i] z).num % 2 ≠ 0)

/-- The extension of $T$ to $\mathbb Q_{(2)}$. -/
def TQ (z : ℚ) : ℚ := if z.num % 2 = 0 then z / 2 else (3 * z + 1) / 2

/-- $g(z) = (2z - 1)/3$ of the written proof. -/
def gQ (z : ℚ) : ℚ := (2 * z - 1) / 3

/-- The value of the lower `K` digits ($\rho \bmod 2^K$). -/
def trunc (z : ℚ) (K : ℕ) : ℕ := ∑ i ∈ Finset.range K, if dig z i then 2 ^ i else 0

/-- The word of the lower `K` digits. -/
def digWord (z : ℚ) (K : ℕ) : List Bool := List.ofFn (fun i : Fin K => dig z i)

/-- The state of the run on an infinite input `s` (before reading position `i`). -/
def stState (M : LTrans Q Γ) (s : ℕ → Bool) : ℕ → Q
  | 0 => M.start
  | i + 1 => M.step (stState M s i) (s i)

/-- The output at position `i` on an infinite input. -/
def stOut (M : LTrans Q Γ) (s : ℕ → Bool) (i : ℕ) : Option Γ := M.out (stState M s i) (s i)

/-- $\Lambda$ of the written proof (from the bottom): from some position on, $\tau(\rho)$ equals a single $\gamma$. -/
def InLam (M : LTrans Q Γ) (z : ℚ) : Prop := ∃ e γ, ∀ i, e ≤ i → stOut M (dig z) i = some γ

/-- (MON) of the written proof: $\lambda$ is nonincreasing, from descent and transitivity (the same as the negation of `Climbs`). -/
def MonLam (M : LTrans Q Γ) (msb : Bool) (X0 : ℕ) : Prop :=
  ∀ n J, X0 < n → 1 ≤ J → (∀ i, i < J → X0 < T^[i] n) → lam M msb (T^[J] n) ≤ lam M msb n

/-- "A reachable bottom class all of whose outputs are $\gamma$" of the written proof. When reading from the top, it is entered by a word starting with 1. -/
def Trap (M : LTrans Q Γ) (msb : Bool) : Prop :=
  ∃ (B : Set Q) (γ : Γ) (u : List Bool), M.runFrom M.start u ∈ B ∧
    (msb = true → u.head? = some true) ∧ ∀ s ∈ B, ∀ b, M.step s b ∈ B ∧ M.out s b = some γ

/-- A "good" run in the written proof: at each step of reading `w` from `s` it stays in `S`, and the output is `γ`. -/
def GoodRun (M : LTrans Q Γ) (S : Set Q) (γ : Γ) : Q → List Bool → Prop
  | _, [] => True
  | q, b :: w => M.step q b ∈ S ∧ M.out q b = some γ ∧ GoodRun M S γ (M.step q b) w

/-- The repeated stream $x y y y \cdots$. -/
def pumpS (x y : List Bool) (i : ℕ) : Bool :=
  if h : i < x.length then x[i] else y.getD ((i - x.length) % y.length) false

end Defs

/-! ## Definitions for reading from the top (the theorem `Z01M_stmt`) -/

section MDefs
variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

/-- Digits read from the top: the digit $\lfloor 2^i\theta\rfloor \bmod 2$ at position `i` of $\theta \in [1,2)$ (position 0 is 1). -/
def mdig (θ : ℚ) (i : ℕ) : Bool := decide (⌊(2 : ℚ) ^ i * θ⌋ % 2 ≠ 0)

/-- Dyadic rationals. -/
def Dyadic (θ : ℚ) : Prop := ∃ k : ℕ, θ.den = 2 ^ k

/-- $\mathcal N(t)$: moves $t > 0$ into $[1,2)$ by a power of 2. -/
noncomputable def Nrm (t : ℚ) : ℚ := t / (2 : ℚ) ^ (Int.log 2 t)

/-- $\Lambda^{\mathrm M}$ of the written proof. -/
def InLamM (M : LTrans Q Γ) (θ : ℚ) : Prop :=
  1 ≤ θ ∧ θ < 2 ∧ ¬ Dyadic θ ∧ ∃ e γ, ∀ i, e ≤ i → stOut M (mdig θ) i = some γ

end MDefs

namespace WAut
variable {P : Type u} [Fintype P] (A : WAut P)

/-- (MON$_C$). -/
def MonC (X0 C : ℕ) : Prop :=
  ∀ n J, X0 < n → 1 ≤ J → (∀ i, i < J → X0 < T^[i] n) → A.W (T^[J] n) ≤ A.W n + C

/-- A reachable bottom class (no outgoing transitions, strongly connected). -/
def Bottom (S : Finset P) : Prop :=
  S.Nonempty ∧ (∃ u, A.runFrom A.start u ∈ S) ∧ (∀ s ∈ S, ∀ b, A.step s b ∈ S) ∧
    ∀ s ∈ S, ∀ t ∈ S, ∃ w, A.runFrom s w = t

/-- Reachable states. -/
def Reachable (s : P) : Prop := ∃ u, A.runFrom A.start u = s

/-- The average over uniform words: $2^{-J}\sum_v \max_{s\in S} W_s(v)$. -/
noncomputable def avgMax (S : Finset P) (J : ℕ) : ℝ :=
  (∑ v : Fin J → Bool, ((S.sup fun s => A.wsum s (List.ofFn v) : ℕ) : ℝ)) / 2 ^ J

/-- The same with $\min$ (0 if `S` is empty). -/
noncomputable def avgMin (S : Finset P) (J : ℕ) : ℝ :=
  (∑ v : Fin J → Bool,
    ((if h : S.Nonempty then S.inf' h (fun s => A.wsum s (List.ofFn v)) else 0 : ℕ) : ℝ)) / 2 ^ J

/-- The stationary average weight $g_S$ of a bottom class ($\lim = \inf$ by subadditivity; Fekete). -/
noncomputable def gB (S : Finset P) : ℝ := ⨅ J : ℕ, A.avgMax S (J + 1) / (J + 1)

/-- The sum of weights on an infinite input (the first `K` digits). -/
def wPref (s : ℕ → Bool) (K : ℕ) : ℕ := A.wsum A.start (List.ofFn (fun i : Fin K => s i))

/-- The density $d(\rho)$ at a rational point. -/
noncomputable def dens (z : ℚ) : ℝ :=
  Filter.limsup (fun K : ℕ => (A.wPref (dig z) K : ℝ) / K) Filter.atTop

end WAut

/-! ## Definitions for the corollary `Z01I1_stmt` -/

/-- The expanded automaton (states: the state of $\tau$, the previous output, and the run length truncated at $\ell_{v_1}+1$). -/
def expandAut {Q : Type u} {Γ : Type v} [DecidableEq Γ] (M : LTrans Q Γ) (v1 : RunVal Γ) :
    WAut (Q × Option Γ × Fin (v1.len + 2)) where
  start := (M.start, none, 0)
  step := fun p b =>
    let o := M.out p.1 b
    (M.step p.1 b, o,
      if o = none then 0 else if o = p.2.1 then ⟨min (p.2.2.val + 1) (v1.len + 1), by omega⟩
      else ⟨1, by omega⟩)
  wt := fun p b =>
    if p.2.1 = some (Prod.fst (α := Γ) v1) ∧ p.2.2.val = v1.len ∧ M.out p.1 b ≠ p.2.1 then 1 else 0

end Collatz.Buchi.R3.Z01
