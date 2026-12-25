import CollatzProof.Buchi.R3.H7.Defs

/-!
# Implementation of the module `U_R` of `H7`

The lemma `parity_word` of the written proof (realizing a parity word, and the formula for the constant).

The proof is by induction on the head of the word (generalizing $A$ and the odd $P$). In one step,
choose $v_0 \in \{0, 1\}$ with $(A + Pv_0) \bmod 2 = [b]$; for $x := A + Pv_0$ use
$T(x + 2Py) = T(x) + P'y$ ($P' = P$ (even), $3P$ (odd)), apply the induction hypothesis to the rest of the word
with $(T(x), P')$, and put $v := v_0 + 2v'$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H7

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.F12

namespace UR

/-- The one-step formula: if $x$ is even, $T(x + 2m) = x/2 + m$ and $2(x/2) = x$. -/
lemma T_even (x m : ℕ) (hx : x % 2 = 0) : T (x + 2 * m) = T x + m ∧ 2 * T x = x := by
  unfold T
  have h1 : (x + 2 * m) % 2 = 0 := by omega
  simp only [h1, hx, ↓reduceIte]
  omega

/-- The one-step formula: if $x$ is odd, $T(x + 2m) = (3x+1)/2 + 3m$ and $2T(x) = 3x + 1$. -/
lemma T_odd (x m : ℕ) (hx : x % 2 = 1) : T (x + 2 * m) = T x + 3 * m ∧ 2 * T x = 3 * x + 1 := by
  unfold T
  have h1 : ¬ (x + 2 * m) % 2 = 0 := by omega
  have h2 : ¬ x % 2 = 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  omega

end UR

theorem parity_word (A P : ℕ) (hP : P % 2 = 1) (π : List Bool) :
    ∃ v, v < 2 ^ π.length ∧ ∀ w : ℕ,
      (∀ i, i < π.length →
        T^[i] (A + P * v + 2 ^ π.length * P * w) % 2 = if π.getD i false then 1 else 0) ∧
      T^[π.length] (A + P * v + 2 ^ π.length * P * w) =
        T^[π.length] (A + P * v) + 3 ^ oddCt π * P * w ∧
      2 ^ π.length * T^[π.length] (A + P * v) = 3 ^ oddCt π * (A + P * v) + cw π := by
  induction π generalizing A P with
  | nil =>
    refine ⟨0, by simp, fun w => ⟨fun i hi => by simp at hi, ?_, ?_⟩⟩
    · simp [oddCt]
    · simp [oddCt, cw]
  | cons b π ih =>
    -- The $v_0$ of the first move
    obtain ⟨v0, hv0, hpar⟩ : ∃ v0, v0 < 2 ∧ (A + P * v0) % 2 = if b then 1 else 0 := by
      by_cases h : A % 2 = if b then 1 else 0
      · exact ⟨0, by omega, by simpa using h⟩
      · refine ⟨1, by omega, ?_⟩
        cases b <;> simp at h ⊢ <;> omega
    set x := A + P * v0 with hx
    -- The next coefficient
    set P' := if b then 3 * P else P with hP'
    have hP'odd : P' % 2 = 1 := by
      rw [hP']; split_ifs <;> omega
    -- The one-step formula: $T(x + 2Py) = T x + P'y$, $2 T x = 3^{[b]} x + [b]$
    have hstep : ∀ y, T (x + 2 * (P * y)) = T x + P' * y := by
      intro y
      cases b
      · have := (UR.T_even x (P * y) (by simpa using hpar)).1
        simpa [hP'] using this
      · have := (UR.T_odd x (P * y) (by simpa using hpar)).1
        rw [this, hP']; simp; ring
    have hstep2 : 2 * T x = (if b then 3 else 1) * x + (if b then 1 else 0) := by
      cases b
      · have := (UR.T_even x 0 (by simpa using hpar)).2
        simpa using this
      · have := (UR.T_odd x 0 (by simpa using hpar)).2
        simpa using this
    obtain ⟨v', hv', hrec⟩ := ih (T x) P' hP'odd
    refine ⟨v0 + 2 * v', ?_, fun w => ?_⟩
    · simp only [List.length_cons, pow_succ]
      omega
    obtain ⟨hpw, hTw, hcw⟩ := hrec w
    -- Rewriting: $A + P(v_0 + 2v') + 2^{n+1}Pw = x + 2(P(v' + 2^n w))$
    have e1 : A + P * (v0 + 2 * v') + 2 ^ (b :: π).length * P * w =
        x + 2 * (P * (v' + 2 ^ π.length * w)) := by
      rw [hx, List.length_cons, pow_succ]; ring
    have e2 : A + P * (v0 + 2 * v') = x + 2 * (P * v') := by rw [hx]; ring
    have h1 : T (A + P * (v0 + 2 * v') + 2 ^ (b :: π).length * P * w) =
        T x + P' * v' + 2 ^ π.length * P' * w := by
      rw [e1, hstep]; ring
    have h2 : T (A + P * (v0 + 2 * v')) = T x + P' * v' := by
      rw [e2, hstep]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [Function.iterate_zero, id, List.getD_cons_zero]
        rw [e1]
        have : (x + 2 * (P * (v' + 2 ^ π.length * w))) % 2 = x % 2 := by omega
        rw [this, hpar]
      | succ i =>
        rw [Function.iterate_succ_apply, h1, List.getD_cons_succ]
        exact hpw i (by simp at hi; omega)
    · rw [List.length_cons, Function.iterate_succ_apply, Function.iterate_succ_apply]
      simp only [List.length_cons] at h1
      rw [h1, h2, hTw]
      rw [oddCt_cons, hP']
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      · simp only [↓reduceIte, pow_add, pow_one]
        ring
    · rw [List.length_cons, Function.iterate_succ_apply, h2, pow_succ]
      rw [cw_cons, oddCt_cons]
      have : 2 ^ π.length * 2 * T^[π.length] (T x + P' * v') =
          2 * (2 ^ π.length * T^[π.length] (T x + P' * v')) := by ring
      rw [this, hcw, e2]
      rw [hP']
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hstep2 ⊢
        rw [pow_add]
        simp only [pow_zero, one_mul, zero_add, add_zero] at hstep2 ⊢
        have : 2 * (3 ^ oddCt π * (T x + P * v') + cw π) =
            3 ^ oddCt π * (2 * T x) + 3 ^ oddCt π * (2 * P * v') + 2 * cw π := by ring
        rw [this, hstep2]; ring
      · simp only [↓reduceIte] at hstep2 ⊢
        rw [pow_add]
        simp only [pow_one] at hstep2 ⊢
        have : 2 * (3 ^ oddCt π * (T x + 3 * P * v') + cw π) =
            3 ^ oddCt π * (2 * T x) + 3 ^ oddCt π * (6 * P * v') + 2 * cw π := by ring
        rw [this, hstep2]; ring

/-- Check (a small case): $A = 5$, $P = 3$, $\pi = (1, 0, 1)$. -/
example : ∃ v, v < 2 ^ 3 ∧ ∀ w : ℕ,
      (∀ i, i < 3 →
        T^[i] (5 + 3 * v + 2 ^ 3 * 3 * w) % 2 = if [true, false, true].getD i false then 1 else 0) ∧
      T^[3] (5 + 3 * v + 2 ^ 3 * 3 * w) = T^[3] (5 + 3 * v) + 3 ^ oddCt [true, false, true] * 3 * w ∧
      2 ^ 3 * T^[3] (5 + 3 * v) = 3 ^ oddCt [true, false, true] * (5 + 3 * v) + cw [true, false, true] :=
  parity_word 5 3 (by norm_num) [true, false, true]

end Collatz.Buchi.R3.H7
