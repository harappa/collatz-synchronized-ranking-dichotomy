import CollatzProof.Buchi.R3.H2.Defs
import CollatzProof.Buchi.R3.H2.U_A1

/-!
# Implementation of module `U_A2`: arithmetic of τ and t, the machine comparing the positions of events

Upstream is `U_A1` (`encPair_cons`, `encPair_zero_zero`).
Internal lemmas are in the namespace `Collatz.Buchi.R3.H2.UA2`.

Invariant of the machine `cmpDFA`: a band in phase 0 measures $\tau$ (the position of the first 0 above the lowest 1), a band in phase 1 measures $t$ (the position
of the first 0 $=$ the number of trailing 1s), by the remaining number (`UA2.E`). The band whose event (reading 0 in phase 1) occurs first has the smaller value.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H2

open Collatz.Buchi Collatz.SyncDicho Collatz.Buchi.R3.F34

universe u

namespace UA2

/-- $\nu_2(2k) = \nu_2(k) + 1$ (`k ≠ 0`). -/
lemma v2_two_mul (k : ℕ) (hk : k ≠ 0) : padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
  rw [padicValNat.mul (by norm_num) hk, padicValNat_self]
  ring

/-- $\nu_2$ of an odd number is 0. -/
lemma v2_odd (n : ℕ) (hn : n % 2 = 1) : padicValNat 2 n = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

end UA2

open UA2

theorem tau_two_mul (m : ℕ) (hm : 1 ≤ m) : tau (2 * m) = tau m + 1 := by
  unfold tau V2
  rw [v2_two_mul m (by omega), pow_succ]
  have h : 2 * m + 2 ^ padicValNat 2 m * 2 = 2 * (m + 2 ^ padicValNat 2 m) := by ring
  rw [h, v2_two_mul _ (by positivity)]

theorem tau_odd (n : ℕ) (hn : n % 2 = 1) : tau n = tOne n := by
  unfold tau V2 tOne
  rw [v2_odd n hn, pow_zero]

theorem tOne_two_mul_add_one (m : ℕ) : tOne (2 * m + 1) = tOne m + 1 := by
  unfold tOne
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, v2_two_mul _ (by omega)]

theorem tOne_two_mul (m : ℕ) : tOne (2 * m) = 0 := by
  unfold tOne
  exact v2_odd _ (by omega)

namespace UA2

/-- The position of the event of a band: $\tau$ in phase 0, $t$ in phase 1. -/
def E (a : Fin 2) (n : ℕ) : ℕ := if a = 0 then tau n else tOne n

/-- In phase 1, for an even number the event is at position 0. -/
lemma E_one_even (n : ℕ) (hn : n % 2 = 0) : E 1 n = 0 := by
  unfold E
  rw [if_neg (by decide)]
  have : n = 2 * (n / 2) := by omega
  rw [this, tOne_two_mul]

/-- A step without an event: the position decreases by 1, and the phase condition is preserved. -/
lemma E_step (a : Fin 2) (n : ℕ) (hside : a = 0 → 1 ≤ n) (hne : ¬ (a = 1 ∧ n % 2 = 0)) :
    E a n = E (if n % 2 = 1 then 1 else a) (n / 2) + 1 ∧
      ((if n % 2 = 1 then 1 else a) = 0 → 1 ≤ n / 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · -- Even: stay in phase 0
    have ha : a = 0 := by
      by_contra ha
      exact hne ⟨by omega, h⟩
    subst ha
    have hn := hside rfl
    have h2 : n = 2 * (n / 2) := by omega
    refine ⟨?_, fun _ => by omega⟩
    rw [if_neg (by omega)]
    unfold E
    rw [if_pos rfl, if_pos rfl]
    conv_lhs => rw [h2]
    exact tau_two_mul _ (by omega)
  · -- Odd: to phase 1
    have h2 : n = 2 * (n / 2) + 1 := by omega
    refine ⟨?_, fun h' => by rw [if_pos h] at h'; exact absurd h' (by decide)⟩
    rw [if_pos h]
    unfold E
    rw [if_neg (show ¬ (1 : Fin 2) = 0 by decide)]
    have ht : tOne n = tOne (n / 2) + 1 := by
      conv_lhs => rw [h2]
      exact tOne_two_mul_add_one _
    split_ifs
    · rw [tau_odd n h, ht]
    · exact ht

/-- A state with a determined result does not move. -/
lemma cmp_stay (q0 : Fin 2 × Fin 2) (acc : Set (Fin 2 × Fin 2 × Fin 4)) :
    ∀ (w : List (ℕ × ℕ)) (q : Fin 2 × Fin 2 × Fin 4), q.2.2 ≠ 0 →
      (cmpDFA q0 acc).evalFrom q w = q := by
  intro w
  induction w with
  | nil => intro q _; rfl
  | cons p w ih =>
    intro q hq
    rw [DFA.evalFrom_cons]
    have : (cmpDFA q0 acc).step q p = q := by
      show cmpStep q p = q
      unfold cmpStep
      rw [if_pos hq]
    rw [this, ih q hq]

/-- The shape of one step (from a state with undetermined result). -/
lemma cmpStep_zero (a b : Fin 2) (d e : ℕ) :
    cmpStep (a, b, 0) (d, e) =
      if (a = 1 ∧ d = 0) ∧ (b = 1 ∧ e = 0) then
        (if d = 1 then 1 else a, if e = 1 then 1 else b, 3)
      else if a = 1 ∧ d = 0 then (if d = 1 then 1 else a, if e = 1 then 1 else b, 1)
      else if b = 1 ∧ e = 0 then (if d = 1 then 1 else a, if e = 1 then 1 else b, 2)
      else (if d = 1 then 1 else a, if e = 1 then 1 else b, 0) := by
  unfold cmpStep
  simp only [ne_eq, not_true_eq_false, if_false, Bool.and_eq_true, decide_eq_true_eq]

/-- The invariant of the comparison machine. -/
lemma cmp_run (q0 : Fin 2 × Fin 2) (acc : Set (Fin 2 × Fin 2 × Fin 4)) :
    ∀ (s y x : ℕ), y + x ≤ s → ∀ a b : Fin 2, (a = 0 → 1 ≤ y) → (b = 0 → 1 ≤ x) →
      (((cmpDFA q0 acc).evalFrom (a, b, 0) (encPair 2 y x)).2.2 = 1 ↔ E a y < E b x) ∧
      ((((cmpDFA q0 acc).evalFrom (a, b, 0) (encPair 2 y x)).2.2 = 3 ∨
        (((cmpDFA q0 acc).evalFrom (a, b, 0) (encPair 2 y x)).2.2 = 0 ∧
          ((cmpDFA q0 acc).evalFrom (a, b, 0) (encPair 2 y x)).1 = 1 ∧
          ((cmpDFA q0 acc).evalFrom (a, b, 0) (encPair 2 y x)).2.1 = 1)) ↔ E a y = E b x) := by
  intro s
  induction s with
  | zero =>
    intro y x hs a b ha hb
    have hy : y = 0 := by omega
    have hx : x = 0 := by omega
    subst hy hx
    have ha1 : a = 1 := by
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with h | h
      · exact absurd (ha h) (by omega)
      · exact h
    have hb1 : b = 1 := by
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with h | h
      · exact absurd (hb h) (by omega)
      · exact h
    subst ha1 hb1
    rw [encPair_zero_zero, DFA.evalFrom_nil]
    simp
  | succ s ih =>
    intro y x hs a b ha hb
    by_cases h0 : y = 0 ∧ x = 0
    · obtain ⟨rfl, rfl⟩ := h0
      exact ih 0 0 (by omega) a b ha hb
    have hne : y ≠ 0 ∨ x ≠ 0 := by tauto
    rw [encPair_cons (le_refl 2) y x hne, DFA.evalFrom_cons]
    have hst : (cmpDFA q0 acc).step (a, b, 0) (y % 2, x % 2) = cmpStep (a, b, 0) (y % 2, x % 2) :=
      rfl
    rw [hst, cmpStep_zero]
    by_cases fy : a = 1 ∧ y % 2 = 0 <;> by_cases fx : b = 1 ∧ x % 2 = 0
    · -- Simultaneous
      rw [if_pos ⟨fy, fx⟩, cmp_stay q0 acc _ _ (by simp)]
      have e1 := E_one_even y fy.2
      have e2 := E_one_even x fx.2
      rw [fy.1, fx.1, e1, e2]
      simp
    · -- `y` first
      rw [if_neg (fun h => fx h.2), if_pos fy, cmp_stay q0 acc _ _ (by simp)]
      have e1 := E_one_even y fy.2
      obtain ⟨e2, -⟩ := E_step b x hb fx
      rw [fy.1, e1, e2]
      simp
    · -- `x` first
      rw [if_neg (fun h => fy h.1), if_neg fy, if_pos fx, cmp_stay q0 acc _ _ (by simp)]
      have e2 := E_one_even x fx.2
      obtain ⟨e1, -⟩ := E_step a y ha fy
      rw [fx.1, e1, e2]
      simp
    · -- No event
      rw [if_neg (fun h => fy h.1), if_neg fy, if_neg fx]
      obtain ⟨e1, s1⟩ := E_step a y ha fy
      obtain ⟨e2, s2⟩ := E_step b x hb fx
      have hlt : y / 2 + x / 2 ≤ s := by omega
      have key := ih (y / 2) (x / 2) hlt _ _ s1 s2
      rw [e1, e2]
      constructor
      · rw [key.1]; omega
      · rw [key.2]; omega

end UA2

open UA2

/-- $\tau(y) < \tau(x)$ ($y, x \ge 1$) is automatic in base 2. -/
theorem rec_tau_lt : l4_Rec 2 (fun y x => 1 ≤ y ∧ 1 ≤ x ∧ tau y < tau x) := by
  have hy : l4_Rec 2 (fun y _ => 1 ≤ y) :=
    l4_rec_congr (fun y x => by simp; omega) (l4_rec_not (l4_rec_lin (le_refl 2) 1 0 0 0))
  have hx : l4_Rec 2 (fun _ x => 1 ≤ x) :=
    l4_rec_congr (fun y x => by omega) (l4_rec_not (l4_rec_xeq (le_refl 2) 0))
  have hM : l4_Rec 2 (fun y x => encPair 2 y x ∈ (cmpDFA (0, 0) cmpLtAcc).accepts) :=
    ⟨_, inferInstance, cmpDFA (0, 0) cmpLtAcc, fun _ _ => Iff.rfl⟩
  refine l4_rec_congr (fun y x => ?_) (l4_rec_and hy (l4_rec_and hx hM))
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have := (cmp_run (0, 0) cmpLtAcc (y + x) y x le_rfl 0 0 (fun _ => h1) (fun _ => h2)).1
    rw [DFA.mem_accepts] at h3
    have h3' := this.mp h3
    simpa [E] using h3'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have := (cmp_run (0, 0) cmpLtAcc (y + x) y x le_rfl 0 0 (fun _ => h1) (fun _ => h2)).1
    rw [DFA.mem_accepts]
    exact this.mpr (by simpa [E] using h3)

/-- $\tau(y) = \tau(x)$ ($y, x \ge 1$) is automatic in base 2. -/
theorem rec_tau_eq : l4_Rec 2 (fun y x => 1 ≤ y ∧ 1 ≤ x ∧ tau y = tau x) := by
  have hy : l4_Rec 2 (fun y _ => 1 ≤ y) :=
    l4_rec_congr (fun y x => by simp; omega) (l4_rec_not (l4_rec_lin (le_refl 2) 1 0 0 0))
  have hx : l4_Rec 2 (fun _ x => 1 ≤ x) :=
    l4_rec_congr (fun y x => by omega) (l4_rec_not (l4_rec_xeq (le_refl 2) 0))
  have hM : l4_Rec 2 (fun y x => encPair 2 y x ∈ (cmpDFA (0, 0) cmpEqAcc).accepts) :=
    ⟨_, inferInstance, cmpDFA (0, 0) cmpEqAcc, fun _ _ => Iff.rfl⟩
  refine l4_rec_congr (fun y x => ?_) (l4_rec_and hy (l4_rec_and hx hM))
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have := (cmp_run (0, 0) cmpEqAcc (y + x) y x le_rfl 0 0 (fun _ => h1) (fun _ => h2)).2
    rw [DFA.mem_accepts] at h3
    have h3' := this.mp h3
    simpa [E] using h3'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have := (cmp_run (0, 0) cmpEqAcc (y + x) y x le_rfl 0 0 (fun _ => h1) (fun _ => h2)).2
    rw [DFA.mem_accepts]
    exact this.mpr (by simpa [E] using h3)

/-- $t(y) < t(x)$ (all $y, x$) is automatic in base 2. -/
theorem rec_tOne_lt : l4_Rec 2 (fun y x => tOne y < tOne x) := by
  refine ⟨_, inferInstance, cmpDFA (1, 1) cmpLtAcc, fun y x => ?_⟩
  have := (cmp_run (1, 1) cmpLtAcc (y + x) y x le_rfl 1 1 (fun h => absurd h (by decide))
    (fun h => absurd h (by decide))).1
  rw [DFA.mem_accepts]
  have hE : ∀ n, E 1 n = tOne n := fun n => by simp [E]
  rw [hE, hE] at this
  exact this

end Collatz.Buchi.R3.H2
