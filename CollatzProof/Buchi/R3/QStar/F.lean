import CollatzProof.Buchi.R3.QStar.Common
import CollatzProof.Buchi.R3.H2.U_B

/-!
# Upper bounds on $q^*(N, r)$: the map $f$ ($q^*(N, r) \le 10$)

A DFA reading $\prec_f$ (`R3.H2.precF`: $y, x \ge 1$ and $(\tau(y), y) <_{\mathrm{lex}} (\tau(x), x)$) from the lowest digit.
The minimal automaton obtained from Walnut (`?lsd_2`) has 9 states, and transitions are
missing at states 2, 3, 6. The missing transitions are sent to a dead state 9, giving a total automaton with 10 states (states 0–8 are numbered as in Walnut).

Meaning of the states (for the remaining pair `(y, x)`, accepted ⟺ the following formula; `τ = tau`, `t = tOne`):
* 0 (start; both inside the trailing 0s): `precF y x`
* 1 (`y` inside a block of 1s, `x` inside 0s): `1 ≤ x ∧ (t y < τ x ∨ (t y = τ x ∧ y < x))`
* 2 (`y` inside 0s, `x` inside a block of 1s): `1 ≤ y ∧ (τ y < t x ∨ (τ y = t x ∧ y ≤ x))`
* 3, 6 (both inside blocks of 1s; two cases by the comparison of the lower parts): `t y < t x ∨ (t y = t x ∧ y < x)` (3), `… ∧ y ≤ x` (6)
* 4 (`τ` of `y` is fixed, `x` inside 0s): `1 ≤ x`
* 5: true; 7: `y < x`; 8: `y ≤ x`; 9: false
The accepting states are 5, 6, 8.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.QStar

open Collatz.Buchi Collatz.Buchi.R3.H2

/-- Walnut's table (state, digit of y, digit of x). Missing transitions go to 9. -/
def fTab : ℕ → ℕ → ℕ → Fin 10
  | 0, 0, 0 => 0 | 0, 1, 0 => 1 | 0, 0, 1 => 2 | 0, _, _ => 3
  | 1, 0, 0 => 4 | 1, 1, 0 => 1 | 1, 0, 1 => 5 | 1, _, _ => 3
  | 2, 0, 1 => 2 | 2, 1, 1 => 6 | 2, _, _ => 9
  | 3, 0, 0 => 7 | 3, 0, 1 => 5 | 3, 1, 1 => 3 | 3, _, _ => 9
  | 4, _, 0 => 4 | 4, _, _ => 5
  | 5, _, _ => 5
  | 6, 0, 0 => 8 | 6, 0, 1 => 5 | 6, 1, 1 => 6 | 6, _, _ => 9
  | 7, 0, 1 => 8 | 7, _, _ => 7
  | 8, 1, 0 => 7 | 8, _, _ => 8
  | _, _, _ => 9

/-- The 10-state DFA for $\prec_f$ (from the lowest digit, minimal padding). -/
def fDFA : DFA (ℕ × ℕ) (Fin 10) where
  step s p := fTab s.val (p.1 % 2) (p.2 % 2)
  start := 0
  accept := {s | s = 5 ∨ s = 6 ∨ s = 8}

/-- Meaning of the states. -/
def fSem (s : Fin 10) (y x : ℕ) : Prop :=
  match s.val with
  | 0 => precF y x
  | 1 => 1 ≤ x ∧ (tOne y < tau x ∨ (tOne y = tau x ∧ y < x))
  | 2 => 1 ≤ y ∧ (tau y < tOne x ∨ (tau y = tOne x ∧ y ≤ x))
  | 3 => tOne y < tOne x ∨ (tOne y = tOne x ∧ y < x)
  | 4 => 1 ≤ x
  | 5 => True
  | 6 => tOne y < tOne x ∨ (tOne y = tOne x ∧ y ≤ x)
  | 7 => y < x
  | 8 => y ≤ x
  | _ => False

lemma tau_zero : tau 0 = 0 := by simp [tau, V2]

lemma tOne_zero : tOne 0 = 0 := by simp [tOne]

/-- Reading one digit of an even number. -/
lemma even_facts (n : ℕ) (h : n % 2 = 0) :
    tOne n = 0 ∧ (n / 2 = 0 → tau n = 0) ∧ (1 ≤ n / 2 → tau n = tau (n / 2) + 1) := by
  have hn : n = 2 * (n / 2) := by omega
  refine ⟨?_, fun h0 => ?_, fun h1 => ?_⟩
  · rw [hn]; exact tOne_two_mul _
  · have : n = 0 := by omega
    rw [this]; exact tau_zero
  · rw [hn, tau_two_mul _ h1]; simp

/-- Reading one digit of an odd number. -/
lemma odd_facts (n : ℕ) (h : n % 2 = 1) :
    tOne n = tOne (n / 2) + 1 ∧ tau n = tOne (n / 2) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hm : (2 * m + 1) / 2 = m := by omega
  rw [hm]
  have e : tOne (2 * m + 1) = tOne m + 1 := tOne_two_mul_add_one m
  exact ⟨e, (tau_odd _ h).trans e⟩

theorem fSem_zero : ∀ s, s ∈ fDFA.accept ↔ fSem s 0 0 := by
  intro s
  fin_cases s <;> simp [fDFA, fSem, precF, tau_zero, tOne_zero]

lemma fSem_step00 (s : Fin 10) (y x : ℕ) (hy : y % 2 = 0) (hx : x % 2 = 0) :
    fSem s y x ↔ fSem (fDFA.step s (y % 2, x % 2)) (y / 2) (x / 2) := by
  obtain ⟨a1, a2, a3⟩ := even_facts y hy
  obtain ⟨b1, b2, b3⟩ := even_facts x hx
  fin_cases s <;> simp [fDFA, fTab, fSem, precF, hy, hx] <;> omega

lemma fSem_step01 (s : Fin 10) (y x : ℕ) (hy : y % 2 = 0) (hx : x % 2 = 1) :
    fSem s y x ↔ fSem (fDFA.step s (y % 2, x % 2)) (y / 2) (x / 2) := by
  obtain ⟨a1, a2, a3⟩ := even_facts y hy
  obtain ⟨b1, b2⟩ := odd_facts x hx
  fin_cases s <;> simp [fDFA, fTab, fSem, precF, hy, hx] <;> omega

lemma fSem_step10 (s : Fin 10) (y x : ℕ) (hy : y % 2 = 1) (hx : x % 2 = 0) :
    fSem s y x ↔ fSem (fDFA.step s (y % 2, x % 2)) (y / 2) (x / 2) := by
  obtain ⟨a1, a2⟩ := odd_facts y hy
  obtain ⟨b1, b2, b3⟩ := even_facts x hx
  fin_cases s <;> simp [fDFA, fTab, fSem, precF, hy, hx] <;> omega

lemma fSem_step11 (s : Fin 10) (y x : ℕ) (hy : y % 2 = 1) (hx : x % 2 = 1) :
    fSem s y x ↔ fSem (fDFA.step s (y % 2, x % 2)) (y / 2) (x / 2) := by
  obtain ⟨a1, a2⟩ := odd_facts y hy
  obtain ⟨b1, b2⟩ := odd_facts x hx
  fin_cases s <;> simp [fDFA, fTab, fSem, precF, hy, hx] <;> omega

theorem fSem_step (s : Fin 10) (y x : ℕ) (_ : y ≠ 0 ∨ x ≠ 0) :
    fSem s y x ↔ fSem (fDFA.step s (y % 2, x % 2)) (y / 2) (x / 2) := by
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · exact fSem_step00 s y x hy hx
  · exact fSem_step01 s y x hy hx
  · exact fSem_step10 s y x hy hx
  · exact fSem_step11 s y x hy hx

/-- `fDFA` recognizes $\prec_f$. -/
theorem fDFA_rec : RelRecognizedBy 2 precF fDFA :=
  relRec_of_sem fDFA fSem precF (fun _ _ => Iff.rfl) fSem_zero fSem_step

theorem precF_irrefl (x : ℕ) : ¬ precF x x := by
  unfold precF; omega

/-- **Upper bound for $f$**: $q^*(N, r) \le 10$ (the form of the written argument and the strong form). -/
theorem f7f : f7f_stmt := by
  have hall : qAll_stmt fMap 10 :=
    qAll_of_order fDFA precF fDFA_rec precF_irrefl prop71aTrans prop71b
  exact ⟨qStarLe_of_qUnif (qUnif_of_qAll hall), hall⟩

end Collatz.Buchi.R3.QStar
