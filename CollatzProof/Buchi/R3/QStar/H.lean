import CollatzProof.Buchi.R3.QStar.Common
import CollatzProof.Buchi.R3.C.Main

/-!
# Upper bounds on $q^*(N, r)$: the map $h$ ($q^*(N, r) \le 5$)

A 5-state DFA reading $\prec_h$ (`R3.C.precH`, $\Phi_h(y) < \Phi_h(x)$) from the lowest digit. The table of the minimal automaton obtained from Walnut (commit `c3343cd54d75`,
`?lsd_2`) is copied as is (with the same state numbers).

Meaning of the states (for the remaining pair `(y, x)`, accepted ⟺ the following formula):
* 0 (start): `precH y x`
* 1: `y < x`; 2: `y + 1 < x`; 3: `y < x + 2`; 4: `y < x + 1`

The accepting states are 3, 4. Letters outside `{0,1}²` are also read by the parities of their two digits (`encPair 2` is not used).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.QStar

open Collatz.Buchi Collatz.Buchi.R3.C

/-- Walnut's table (state, digit of y, digit of x). -/
def hTab : ℕ → ℕ → ℕ → Fin 5
  | 0, 0, 0 => 1 | 0, 1, 0 => 2 | 0, 0, 1 => 3 | 0, _, _ => 1
  | 1, 0, 1 => 4 | 1, _, _ => 1
  | 2, 1, 0 => 2 | 2, _, _ => 1
  | 3, 0, 1 => 3 | 3, _, _ => 4
  | _, 1, 0 => 1 | _, _, _ => 4

/-- The 5-state DFA for $\prec_h$ (from the lowest digit, minimal padding). -/
def hDFA : DFA (ℕ × ℕ) (Fin 5) where
  step s p := hTab s.val (p.1 % 2) (p.2 % 2)
  start := 0
  accept := {s | s = 3 ∨ s = 4}

/-- Meaning of the states. -/
def hSem (s : Fin 5) (y x : ℕ) : Prop :=
  match s.val with
  | 0 => precH y x
  | 1 => y < x
  | 2 => y + 1 < x
  | 3 => y < x + 2
  | _ => y < x + 1

theorem hSem_zero : ∀ s, s ∈ hDFA.accept ↔ hSem s 0 0 := by
  intro s
  fin_cases s <;> simp [hDFA, hSem, precH, phiH]

theorem hSem_step (s : Fin 5) (y x : ℕ) (_ : y ≠ 0 ∨ x ≠ 0) :
    hSem s y x ↔ hSem (hDFA.step s (y % 2, x % 2)) (y / 2) (x / 2) := by
  have hy := Nat.mod_two_eq_zero_or_one y
  have hx := Nat.mod_two_eq_zero_or_one x
  rcases hy with hy | hy <;> rcases hx with hx | hx <;> fin_cases s <;>
    simp [hDFA, hTab, hSem, precH, phiH, hy, hx] <;> omega

/-- `hDFA` recognizes $\prec_h$. -/
theorem hDFA_rec : RelRecognizedBy 2 precH hDFA :=
  relRec_of_sem hDFA hSem precH (fun _ _ => Iff.rfl) hSem_zero hSem_step

/-- **Upper bound for $h$**: $q^*(N, r) \le 5$ (the form of the written argument and the strong form). -/
theorem f7h : f7h_stmt := by
  have hall : qAll_stmt hMap 5 :=
    qAll_of_order hDFA precH hDFA_rec (fun x h => lt_irrefl _ h) prop73aTrans prop73b
  exact ⟨qStarLe_of_qUnif (qUnif_of_qAll hall), hall⟩

end Collatz.Buchi.R3.QStar
