import CollatzProof.Buchi.R3.H2.Statements

/-!
# Shared definitions of `R3/H2` (no `sorry`)

Definitions of the machines and bookkeeping shared by the modules `U_*.lean` of `R3/H2`. The statements are in `Statements.lean`.
The machines here do not appear in the types of the lemmas that the modules share
(they are candidates for the witnesses of existential claims such as `rec_tau_lt`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H2

open Collatz.Buchi

/-- The single-band machine for the powers of 2 (from the low end: a run of 0, one 1, a run of 0). Used on base-2 digits. -/
def pow2DFA : DFA ℕ (Fin 3) where
  step q d := if q = 0 then (if d = 0 then 0 else if d = 1 then 1 else 2)
    else if q = 1 then (if d = 0 then 1 else 2) else 2
  start := 0
  accept := {1}

/-- One step of the comparison machine. The state is (phase of `y`, phase of `x`, result). Phase 0: no 1 seen yet; 1: a 1 has been seen. Result 0: undetermined,
1: the event of `y` comes first, 2: `x` comes first, 3: simultaneous. Event = reading 0 in phase 1. Once the result is determined, the state does not move.
With start phases `(0,0)` it compares $\tau$ (the position of the first 0 above the lowest 1); with `(1,1)` it compares $t$ (the number of trailing 1s). -/
def cmpStep (q : Fin 2 × Fin 2 × Fin 4) (p : ℕ × ℕ) : Fin 2 × Fin 2 × Fin 4 :=
  if q.2.2 ≠ 0 then q else
    let fy : Bool := q.1 = 1 && p.1 = 0
    let fx : Bool := q.2.1 = 1 && p.2 = 0
    let ny : Fin 2 := if p.1 = 1 then 1 else q.1
    let nx : Fin 2 := if p.2 = 1 then 1 else q.2.1
    if fy && fx then (ny, nx, 3) else if fy then (ny, nx, 1) else if fx then (ny, nx, 2) else (ny, nx, 0)

/-- The comparison machine (start phases `q0`, accepting set `acc`). -/
def cmpDFA (q0 : Fin 2 × Fin 2) (acc : Set (Fin 2 × Fin 2 × Fin 4)) :
    DFA (ℕ × ℕ) (Fin 2 × Fin 2 × Fin 4) where
  step := cmpStep
  start := (q0.1, q0.2, 0)
  accept := acc

/-- The accepting set for "`y` comes first" ($<$). -/
def cmpLtAcc : Set (Fin 2 × Fin 2 × Fin 4) := {q | q.2.2 = 1}

/-- Accepting set for "simultaneous" ($=$): the events were simultaneous inside the word, or both are in phase 1 at its end (simultaneous right after the word). -/
def cmpEqAcc : Set (Fin 2 × Fin 2 × Fin 4) := {q | q.2.2 = 3 ∨ (q.2.2 = 0 ∧ q.1 = 1 ∧ q.2.1 = 1)}

/-- The machine for the graph of $\Phi(n)=2^{\nu_2(n+1)}$ (from the low end: a run of `(1,0)`, one `(0,1)`, a run of `(·,0)`). -/
def phi45DFA : DFA (ℕ × ℕ) (Fin 3) where
  step q p := if q = 0 then (if p = (1, 0) then 0 else if p = (0, 1) then 1 else 2)
    else if q = 1 then (if p.2 = 0 ∧ p.1 ≤ 1 then 1 else 2) else 2
  start := 0
  accept := {1}

/-- The one-step exponent $\epsilon(x)$ of Proposition `prop:pow2-mult`: $-1$ on even numbers, $e_r$ on odd $x \equiv r \pmod{2^K}$. -/
def epsZ (K : ℕ) (e : ℕ → ℕ) (x : ℕ) : ℤ := if x % 2 = 0 then -1 else (e (x % 2 ^ K) : ℤ)

/-- The exponent $\omega_i(u) = \sum_{l<i} \epsilon(u_l)$ of Proposition `prop:pow2-mult` ($u_l = \psi^l(u)$). -/
def omg (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ) (u i : ℕ) : ℤ :=
  ∑ l ∈ Finset.range i, epsZ K e ((psiMap K e β)^[l] u)

end Collatz.Buchi.R3.H2
