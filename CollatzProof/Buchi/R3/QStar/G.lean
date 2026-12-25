import CollatzProof.Buchi.R3.QStar.Common
import CollatzProof.Buchi.R3.H2.U_C

/-!
# Upper bounds on $q^*(N, r)$: the map $g$ ($q^*(N, r) \le 22$)

A DFA reading $\prec_g$ (`R3.H2.precG`: $(\theta(y), \varphi(y)) <_{\mathrm{lex}} (\theta(x), \varphi(x))$) from the lowest digit.
The minimal automaton obtained from Walnut (`?lsd_2`) has 21 states, and transitions are missing at states 4, 11, 13, 15.
The missing transitions are sent to a dead state 21, giving a total automaton with 22 states (states 0–20 are numbered as in Walnut).

The meaning of the states (for the remaining pair `(y, x)`, accepted ⟺ the following formula; `P = IsPow2`, `t = tOne`) is in the docstring of `gSem`.
The accepting states are 2, 5, 8, 9, 13, 14, 17, 18, 20.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.QStar

open Collatz.Buchi Collatz.Buchi.R3.H2

/-- Walnut's table (state, digit of y, digit of x). Missing transitions go to 21. -/
def gTab : ℕ → ℕ → ℕ → Fin 22
  | 0, 0, 0 => 1 | 0, 0, 1 => 3 | 0, 1, 0 => 2 | 0, _, _ => 4
  | 1, 0, 0 => 1 | 1, 0, 1 => 6 | 1, 1, 0 => 5 | 1, _, _ => 7
  | 2, 0, 0 => 2 | 2, 0, 1 => 9 | 2, 1, 0 => 8 | 2, _, _ => 10
  | 3, 0, 0 => 3 | 3, 0, 1 => 12 | 3, 1, 0 => 11 | 3, _, _ => 13
  | 4, 0, 0 => 11 | 4, 0, 1 => 14 | 4, 1, 1 => 15 | 4, _, _ => 21
  | 5, 0, 0 => 5 | 5, 0, 1 => 17 | 5, 1, 0 => 16 | 5, _, _ => 7
  | 6, 0, 0 => 6 | 6, 0, 1 => 18 | 6, 1, 0 => 7 | 6, _, _ => 17
  | 7, 0, 1 => 17 | 7, _, _ => 7
  | 8, _, 0 => 8 | 8, _, _ => 10
  | 9, 0, 0 => 9 | 9, 1, 0 => 10 | 9, _, _ => 14
  | 10, _, 0 => 10 | 10, _, _ => 14
  | 11, 0, 0 => 11 | 11, 0, 1 => 13 | 11, _, _ => 21
  | 12, 0, _ => 12 | 12, _, _ => 13
  | 13, 0, _ => 13 | 13, _, _ => 21
  | 14, _, _ => 14
  | 15, 0, 1 => 14 | 15, 1, 1 => 15 | 15, _, _ => 21
  | 16, 0, 0 => 16 | 16, 0, 1 => 19 | 16, 1, 0 => 16 | 16, _, _ => 7
  | 17, 1, 0 => 7 | 17, _, _ => 17
  | 18, 0, _ => 18 | 18, 1, 0 => 20 | 18, _, _ => 17
  | 19, 0, 0 => 19 | 19, 1, 0 => 7 | 19, _, _ => 17
  | 20, 0, 0 => 20 | 20, 0, 1 => 17 | 20, _, _ => 7
  | _, _, _ => 21

/-- The 22-state DFA for $\prec_g$ (from the lowest digit, minimal padding). -/
def gDFA : DFA (ℕ × ℕ) (Fin 22) where
  step s p := gTab s.val (p.1 % 2) (p.2 % 2)
  start := 0
  accept := {s | s = 2 ∨ s = 5 ∨ s = 8 ∨ s = 9 ∨ s = 13 ∨ s = 14 ∨ s = 17 ∨ s = 18 ∨ s = 20}

/-- Meaning of the states. 0: `precG`. 1: `(P y ∧ ¬P x) ∨ ((P y ↔ P x) ∧ y < x)`. 2: `y = 0 ∨ ¬P x`.
3: `x ≠ 0 ∧ P y`. 4: `(y = 0 ∧ x ≠ 0) ∨ (y, x odd ∧ t y < t x) ∨ (y even ∧ y ≠ 0 ∧ x odd)`.
5: `y = 0 ∨ (¬P x ∧ y < x)`. 6: `x ≠ 0 ∧ (P y ∨ y ≤ x)`. 7: `y < x`. 8: `¬P x`. 9: `y = 0 ∨ x ≠ 0`.
10: `x ≠ 0`. 11: `y = 0 ∧ x ≠ 0`. 12: `P y`. 13: `y = 0`. 14: true. 15: `t y < t x`. 16: `¬P x ∧ y < x`.
17: `y ≤ x`. 18: `P y ∨ y ≤ x`. 19: `x ≠ 0 ∧ y ≤ x`. 20: `y = 0 ∨ y < x`. 21: false. -/
def gSem (s : Fin 22) (y x : ℕ) : Prop :=
  match s.val with
  | 0 => precG y x
  | 1 => (IsPow2 y ∧ ¬ IsPow2 x) ∨ ((IsPow2 y ↔ IsPow2 x) ∧ y < x)
  | 2 => y = 0 ∨ ¬ IsPow2 x
  | 3 => x ≠ 0 ∧ IsPow2 y
  | 4 => (y = 0 ∧ x ≠ 0) ∨ (y % 2 = 1 ∧ x % 2 = 1 ∧ tOne y < tOne x) ∨
          (y % 2 = 0 ∧ y ≠ 0 ∧ x % 2 = 1)
  | 5 => y = 0 ∨ (¬ IsPow2 x ∧ y < x)
  | 6 => x ≠ 0 ∧ (IsPow2 y ∨ y ≤ x)
  | 7 => y < x
  | 8 => ¬ IsPow2 x
  | 9 => y = 0 ∨ x ≠ 0
  | 10 => x ≠ 0
  | 11 => y = 0 ∧ x ≠ 0
  | 12 => IsPow2 y
  | 13 => y = 0
  | 14 => True
  | 15 => tOne y < tOne x
  | 16 => ¬ IsPow2 x ∧ y < x
  | 17 => y ≤ x
  | 18 => IsPow2 y ∨ y ≤ x
  | 19 => x ≠ 0 ∧ y ≤ x
  | 20 => y = 0 ∨ y < x
  | _ => False

/-! ## Facts about reading one digit -/

lemma isPow2_pos {n : ℕ} (h : IsPow2 n) : 1 ≤ n := by
  obtain ⟨e, rfl⟩ := h
  exact Nat.one_le_two_pow

lemma isPow2_even (n : ℕ) (h : n % 2 = 0) : IsPow2 n ↔ IsPow2 (n / 2) := by
  have hn : n = 2 * (n / 2) := by omega
  conv_lhs => rw [hn]
  exact UA1.isPow2_two_mul _

lemma isPow2_odd' (n : ℕ) (h : n % 2 = 1) : IsPow2 n ↔ n / 2 = 0 := by
  rw [UA1.isPow2_odd n h]; omega

lemma tOne_even (n : ℕ) (h : n % 2 = 0) : tOne n = 0 := by
  have hn : n = 2 * (n / 2) := by omega
  rw [hn]; exact tOne_two_mul _

lemma tOne_odd (n : ℕ) (h : n % 2 = 1) : tOne n = tOne (n / 2) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rw [show (2 * m + 1) / 2 = m by omega]
  exact tOne_two_mul_add_one m

/-! ## Reading one digit for $\theta$ and $\varphi$ (used for the initial state) -/

lemma tp_even_pow (m : ℕ) (hm : IsPow2 m) : thetaG (2 * m) = 0 ∧ phiG (2 * m) = 2 * m := by
  have h2 : IsPow2 (2 * m) := (UA1.isPow2_two_mul m).2 hm
  unfold thetaG phiG
  rw [if_pos h2, if_pos h2]
  exact ⟨rfl, rfl⟩

lemma tp_even_npow (m : ℕ) (hm : ¬ IsPow2 m) : thetaG (2 * m) = 3 ∧ phiG (2 * m) = 2 * m := by
  have h2 : ¬ IsPow2 (2 * m) := fun h => hm ((UA1.isPow2_two_mul m).1 h)
  have h1 : ¬ (2 * m % 4 = 1 ∧ 5 ≤ 2 * m) := by omega
  have h3 : ¬ (2 * m % 4 = 3) := by omega
  unfold thetaG phiG
  rw [if_neg h2, if_neg h2, if_neg h1, if_neg h1, if_neg h3, if_neg h3]
  exact ⟨rfl, rfl⟩

lemma tp_one : thetaG 1 = 0 ∧ phiG 1 = 1 := by
  have h1 : IsPow2 1 := ⟨0, rfl⟩
  unfold thetaG phiG
  rw [if_pos h1, if_pos h1]
  exact ⟨rfl, rfl⟩

lemma tp_odd_odd (m : ℕ) (hm : m % 2 = 1) :
    thetaG (2 * m + 1) = 2 ∧ phiG (2 * m + 1) = 2 ^ (tOne m + 1) - 1 := by
  have h2 : ¬ IsPow2 (2 * m + 1) := by
    rw [UA1.isPow2_odd _ (by omega)]; omega
  have h1 : ¬ ((2 * m + 1) % 4 = 1 ∧ 5 ≤ 2 * m + 1) := by omega
  have h3 : (2 * m + 1) % 4 = 3 := by omega
  unfold thetaG phiG
  rw [if_neg h2, if_neg h2, if_neg h1, if_neg h1, if_pos h3, if_pos h3, tOne_two_mul_add_one]
  exact ⟨rfl, rfl⟩

lemma tp_odd_even (m : ℕ) (hm : m % 2 = 0) (h0 : m ≠ 0) :
    thetaG (2 * m + 1) = 1 ∧ phiG (2 * m + 1) = 0 := by
  have h2 : ¬ IsPow2 (2 * m + 1) := by
    rw [UA1.isPow2_odd _ (by omega)]; omega
  have h1 : (2 * m + 1) % 4 = 1 ∧ 5 ≤ 2 * m + 1 := by omega
  unfold thetaG phiG
  rw [if_neg h2, if_neg h2, if_pos h1, if_pos h1]
  exact ⟨rfl, rfl⟩

lemma pow_sub_one_lt (a b : ℕ) : 2 ^ a - 1 < 2 ^ b - 1 ↔ a < b := by
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h := Nat.pow_lt_pow_iff_right (a := 2) (n := a) (m := b) (by norm_num)
  generalize 2 ^ a = A at *
  generalize 2 ^ b = B at *
  omega

/-- Case split for one number after reading one digit ($\theta, \varphi$ written in terms of the remaining number). -/
lemma tp_cases (n : ℕ) :
    (n % 2 = 0 ∧ (IsPow2 (n / 2) ∧ 1 ≤ n / 2) ∧ thetaG n = 0 ∧ phiG n = n) ∨
    (n % 2 = 0 ∧ ¬ IsPow2 (n / 2) ∧ thetaG n = 3 ∧ phiG n = n) ∨
    (n % 2 = 1 ∧ n / 2 = 0 ∧ thetaG n = 0 ∧ phiG n = 1) ∨
    (n % 2 = 1 ∧ (n / 2) % 2 = 1 ∧ thetaG n = 2 ∧ phiG n = 2 ^ (tOne (n / 2) + 1) - 1) ∨
    (n % 2 = 1 ∧ ((n / 2) % 2 = 0 ∧ n / 2 ≠ 0) ∧ thetaG n = 1 ∧ phiG n = 0) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [show 2 * m / 2 = m by omega]
    by_cases hm : IsPow2 m
    · exact Or.inl ⟨h, ⟨hm, isPow2_pos hm⟩, tp_even_pow m hm⟩
    · exact Or.inr (Or.inl ⟨h, hm, tp_even_npow m hm⟩)
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [show (2 * m + 1) / 2 = m by omega]
    by_cases h0 : m = 0
    · subst h0; exact Or.inr (Or.inr (Or.inl ⟨h, rfl, by simpa using tp_one⟩))
    · rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, ⟨hm, h0⟩, tp_odd_even m hm h0⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hm, tp_odd_odd m hm⟩)))

lemma pow_cases (n : ℕ) : (IsPow2 n ∧ 1 ≤ n) ∨ ¬ IsPow2 n := by
  by_cases h : IsPow2 n
  · exact Or.inl ⟨h, isPow2_pos h⟩
  · exact Or.inr h

/-! ## Verification of the meaning of the states -/

theorem gSem_zero : ∀ s, s ∈ gDFA.accept ↔ gSem s 0 0 := by
  intro s
  have h0 : ¬ IsPow2 0 := UA1.not_isPow2_zero
  have t0 : thetaG 0 = 3 ∧ phiG 0 = 0 := by simpa using tp_even_npow 0 h0
  fin_cases s <;> simp [gDFA, gSem, precG, h0, t0.1, t0.2, tOne]

set_option maxHeartbeats 4000000 in
/-- Reading one digit from the initial state. -/
theorem gSem_step_start (y x : ℕ) :
    gSem 0 y x ↔ gSem (gDFA.step 0 (y % 2, x % 2)) (y / 2) (x / 2) := by
  show precG y x ↔ _
  unfold precG
  rcases tp_cases y with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
      ⟨a1, a2, a3, a4⟩ <;>
    rcases tp_cases x with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
      ⟨b1, b2, b3, b4⟩ <;>
    simp [gDFA, gTab, gSem, a1, a2, a3, a4, b1, b2, b3, b4, pow_sub_one_lt] <;> omega

set_option maxHeartbeats 4000000 in
lemma gSem_step00 (s : Fin 22) (hs : s ≠ 0) (y x : ℕ) (hy : y % 2 = 0) (hx : x % 2 = 0) :
    gSem s y x ↔ gSem (gDFA.step s (y % 2, x % 2)) (y / 2) (x / 2) := by
  have Py := isPow2_even y hy
  have Px := isPow2_even x hx
  have ty := tOne_even y hy
  have tx := tOne_even x hx
  rcases pow_cases (y / 2) with ⟨hpy, _⟩ | hpy <;> rcases pow_cases (x / 2) with ⟨hpx, _⟩ | hpx <;>
    fin_cases s <;> (try exact absurd rfl hs) <;>
    simp [gDFA, gTab, gSem, hy, hx, Py, Px, ty, tx, hpy, hpx] <;> omega

set_option maxHeartbeats 4000000 in
lemma gSem_step01 (s : Fin 22) (hs : s ≠ 0) (y x : ℕ) (hy : y % 2 = 0) (hx : x % 2 = 1) :
    gSem s y x ↔ gSem (gDFA.step s (y % 2, x % 2)) (y / 2) (x / 2) := by
  have Py := isPow2_even y hy
  have Px := isPow2_odd' x hx
  have ty := tOne_even y hy
  have tx := tOne_odd x hx
  rcases pow_cases (y / 2) with ⟨hpy, _⟩ | hpy <;> rcases pow_cases (x / 2) with ⟨hpx, _⟩ | hpx <;>
    fin_cases s <;> (try exact absurd rfl hs) <;>
    simp [gDFA, gTab, gSem, hy, hx, Py, Px, ty, tx, hpy, hpx] <;> omega

set_option maxHeartbeats 4000000 in
lemma gSem_step10 (s : Fin 22) (hs : s ≠ 0) (y x : ℕ) (hy : y % 2 = 1) (hx : x % 2 = 0) :
    gSem s y x ↔ gSem (gDFA.step s (y % 2, x % 2)) (y / 2) (x / 2) := by
  have Py := isPow2_odd' y hy
  have Px := isPow2_even x hx
  have ty := tOne_odd y hy
  have tx := tOne_even x hx
  rcases pow_cases (y / 2) with ⟨hpy, _⟩ | hpy <;> rcases pow_cases (x / 2) with ⟨hpx, _⟩ | hpx <;>
    fin_cases s <;> (try exact absurd rfl hs) <;>
    simp [gDFA, gTab, gSem, hy, hx, Py, Px, ty, tx, hpy, hpx] <;> omega

set_option maxHeartbeats 4000000 in
lemma gSem_step11 (s : Fin 22) (hs : s ≠ 0) (y x : ℕ) (hy : y % 2 = 1) (hx : x % 2 = 1) :
    gSem s y x ↔ gSem (gDFA.step s (y % 2, x % 2)) (y / 2) (x / 2) := by
  have Py := isPow2_odd' y hy
  have Px := isPow2_odd' x hx
  have ty := tOne_odd y hy
  have tx := tOne_odd x hx
  rcases pow_cases (y / 2) with ⟨hpy, _⟩ | hpy <;> rcases pow_cases (x / 2) with ⟨hpx, _⟩ | hpx <;>
    fin_cases s <;> (try exact absurd rfl hs) <;>
    simp [gDFA, gTab, gSem, hy, hx, Py, Px, ty, tx, hpy, hpx] <;> omega

theorem gSem_step (s : Fin 22) (y x : ℕ) (_ : y ≠ 0 ∨ x ≠ 0) :
    gSem s y x ↔ gSem (gDFA.step s (y % 2, x % 2)) (y / 2) (x / 2) := by
  by_cases hs : s = 0
  · subst hs; exact gSem_step_start y x
  · rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · exact gSem_step00 s hs y x hy hx
    · exact gSem_step01 s hs y x hy hx
    · exact gSem_step10 s hs y x hy hx
    · exact gSem_step11 s hs y x hy hx

/-- `gDFA` recognizes $\prec_g$. -/
theorem gDFA_rec : RelRecognizedBy 2 precG gDFA :=
  relRec_of_sem gDFA gSem precG (fun _ _ => Iff.rfl) gSem_zero gSem_step

theorem precG_irrefl (x : ℕ) : ¬ precG x x := by
  unfold precG; omega

/-- **Upper bound for $g$**: $q^*(N, r) \le 22$ (the form of the written argument and the strong form). -/
theorem f7g : f7g_stmt := by
  have hall : qAll_stmt gMap 22 :=
    qAll_of_order gDFA precG gDFA_rec precG_irrefl prop72aTrans prop72b
  exact ⟨qStarLe_of_qUnif (qUnif_of_qAll hall), hall⟩

end Collatz.Buchi.R3.QStar
