/-
The module `U_CNT2` of `R3/Z50` (part of the proof of `Z50.claimA_stmt` and `Z50.claimB_stmt`).
It builds on the modules imported below.
-/
import CollatzProof.Buchi.R3.Z50.Statements
import CollatzProof.Buchi.R3.Z50.Defs
import CollatzProof.Buchi.R3.Z50.U_BASEW
import CollatzProof.Buchi.R3.Z50.U_PUMP

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z50

open Collatz.Buchi
open Filter Topology

namespace UCNT2

theorem wins_rep (b : ℕ) (hb : 1 ≤ b) (c : Bool) (a : ℕ) :
    wins b (List.replicate a c) = List.replicate (a + 1 - b) (List.replicate b c) := by
  induction a with
  | zero => simp [wins]; omega
  | succ a ih =>
    rw [List.replicate_succ, wins]
    split_ifs with h
    · have h' : b ≤ a + 1 := by simpa using h
      rw [← List.replicate_succ, List.take_replicate, ih, show min b (a + 1) = b by omega,
        show a + 1 + 1 - b = (a + 1 - b) + 1 by omega, List.replicate_succ]
    · simp at h
      rw [show a + 1 + 1 - b = 0 by omega]
      rfl

theorem wins1_map (w : List Bool) : wins 1 w = w.map (fun a => [a]) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [wins_cons 1 a w (by omega), ih]; simp

theorem wins2_cc (x y : Bool) (w : List Bool) : wins 2 (x :: y :: w) = [x, y] :: wins 2 (y :: w) := by
  rw [wins_cons 2 x (y :: w) (by simp)]
  simp

theorem wins2_single (x : Bool) : wins 2 [x] = [] := by simp [wins]

theorem wins2_append (l₁ : List Bool) (x y : Bool) (l₂ : List Bool) :
    wins 2 (l₁ ++ [x] ++ y :: l₂) = wins 2 (l₁ ++ [x]) ++ [x, y] :: wins 2 (y :: l₂) := by
  induction l₁ with
  | nil => simp [wins2_cc, wins2_single]
  | cons a l ih =>
    have hne : 1 ≤ (l ++ [x]).length := by simp
    rw [List.cons_append, List.cons_append, wins_cons 2 a _ (by simp <;> omega), wins_cons 2 a _ (by simp <;> omega)]
    rw [ih]
    have : List.take 2 (a :: (l ++ [x] ++ y :: l₂)) = List.take 2 (a :: (l ++ [x])) := by
      rw [List.take_succ_cons, List.take_succ_cons, List.take_append_of_le_length hne]
    rw [this, List.cons_append]

theorem altW_succ (B : ℕ) : altW (B + 1) = false :: true :: altW B := by
  simp [altW, List.replicate_succ]

theorem altW_succ' (B : ℕ) : altW (B + 1) = altW B ++ [false] ++ [true] := by
  simp [altW, List.replicate_succ']

theorem wins2_altW (B : ℕ) : (wins 2 (altW (B + 1))).Perm
    (List.replicate (B + 1) [false, true] ++ List.replicate B [true, false]) := by
  induction B with
  | zero => rw [altW_succ]; simp [altW, wins2_cc, wins2_single]
  | succ B ih =>
    rw [altW_succ, altW_succ, wins2_cc, wins2_cc, ← altW_succ]
    refine (List.Perm.cons _ (List.Perm.cons _ ih)).trans ?_
    have e : List.replicate (B + 1 + 1) [false, true] ++ List.replicate (B + 1) [true, false] =
        [false, true] :: (List.replicate (B + 1) [false, true] ++ [true, false] :: List.replicate B [true, false]) := by
      simp [List.replicate_succ]
    rw [e]
    exact List.Perm.cons _ List.perm_middle.symm

end UCNT2

/-- $\mathrm{bin}(\mathrm{altN}(A, B)) = 1^A(01)^B$ ($A \ge 1$). -/
theorem wd_altN (A B : ℕ) (hA : 1 ≤ A) : wd (altN A B) = List.replicate A true ++ altW B := by
  have hne : ∀ B, altN A B ≠ 0 := by
    intro B
    induction B with
    | zero =>
      simp only [altN]
      have : 2 ≤ 2 ^ A := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hA
      omega
    | succ B _ => simp only [altN]; omega
  induction B with
  | zero =>
    simp only [altN]
    have := wd_shift_ones 0 A
    simp only [zero_mul, zero_add] at this
    rw [this]
    simp [wd, altW]
  | succ B ih =>
    simp only [altN]
    rw [show 4 * altN A B + 1 = 2 * (2 * altN A B) + 1 by ring, wd_two_mul_add_one,
      wd_two_mul _ (hne B), ih, UCNT2.altW_succ']
    simp

/-- $\mathrm{altN}(A, B) \ne 0$ ($A \ge 1$). -/
theorem altN_ne_zero (A B : ℕ) (hA : 1 ≤ A) : altN A B ≠ 0 := by
  induction B with
  | zero =>
    simp only [altN]
    have : 2 ≤ 2 ^ A := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hA
    omega
  | succ B _ => simp only [altN]; omega

/-- The family $1^A 0^C$ of step 1 for $b = 1$: $C$ zeros and $A$ ones. -/
theorem cnt1_family (A C : ℕ) (hA : 1 ≤ A) : cnt 1 (2 ^ C * (2 ^ A - 1)) = vec1 C A := by
  have hw : wd (2 ^ C * (2 ^ A - 1)) = List.replicate A true ++ List.replicate C false := by
    have h1 : 2 ≤ 2 ^ A := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hA
    have := wd_shift_ones 0 A
    simp only [zero_mul, zero_add] at this
    rw [mul_comm, wd_shift_zero _ (by omega), this]
    simp [wd]
  funext u
  obtain ⟨x, rfl⟩ : ∃ x, u = fun _ => x := ⟨u 0, by funext i; fin_cases i; rfl⟩
  unfold cnt
  rw [hw, UCNT2.wins1_map]
  cases x <;> simp [vec1, List.count_replicate]

/-- The window counts of the family $1^A(01)^B0^C$ of step 1: $\{00{:}C-1,\ 01{:}B,\ 10{:}B + [C \ge 1],\ 11{:}A-1\}$ (the written proof treats the case $C \ge 1$). -/
theorem cnt2_family (A B C : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    cnt 2 (2 ^ C * altN A B) = vec2 (C - 1) B (B + min C 1) (A - 1) := by
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  have hw : wd (2 ^ C * altN (A' + 1) (B' + 1)) =
      List.replicate (A' + 1) true ++ altW (B' + 1) ++ List.replicate C false := by
    rw [mul_comm, wd_shift_zero _ (altN_ne_zero _ _ hA) C, wd_altN _ _ hA]
  -- Split the list of windows into three blocks
  have hsplit : wins 2 (List.replicate (A' + 1) true ++ altW (B' + 1) ++ List.replicate C false) =
      wins 2 (List.replicate (A' + 1) true) ++ [true, false] :: wins 2 (altW (B' + 1) ++ List.replicate C false) := by
    have e1 : List.replicate (A' + 1) true ++ altW (B' + 1) ++ List.replicate C false =
        List.replicate A' true ++ [true] ++ false :: (true :: altW B' ++ List.replicate C false) := by
      rw [UCNT2.altW_succ, List.replicate_succ']; simp
    rw [e1, UCNT2.wins2_append, ← List.replicate_succ', ← List.cons_append, ← UCNT2.altW_succ]
  have htail : ∀ u : Fin 2 → Bool, (wins 2 (altW (B' + 1) ++ List.replicate C false)).count (List.ofFn u) =
      (wins 2 (altW (B' + 1))).count (List.ofFn u) +
        (if C = 0 then 0 else (if [true, false] == List.ofFn u then 1 else 0) +
          (wins 2 (List.replicate C false)).count (List.ofFn u)) := by
    intro u
    rcases Nat.eq_zero_or_pos C with hC | hC
    · subst hC; simp
    · obtain ⟨C', rfl⟩ : ∃ C', C = C' + 1 := ⟨C - 1, by omega⟩
      rw [List.replicate_succ, UCNT2.altW_succ', UCNT2.wins2_append, ← UCNT2.altW_succ',
        ← List.replicate_succ, if_neg (by omega), List.count_append, List.count_cons]
      ring
  funext u
  obtain ⟨x, y, rfl⟩ : ∃ x y, u = ![x, y] := ⟨u 0, u 1, by funext i; fin_cases i <;> rfl⟩
  unfold cnt
  rw [hw, hsplit, List.count_append, List.count_cons, htail, (UCNT2.wins2_altW B').count_eq,
    UCNT2.wins_rep 2 (by norm_num), UCNT2.wins_rep 2 (by norm_num)]
  rcases Nat.eq_zero_or_pos C with hC | hC
  · subst hC
    cases x <;> cases y <;> simp [vec2, List.count_replicate]
  · cases x <;> cases y <;> simp [vec2, List.count_replicate, hC.ne'] <;> omega

/-- The family $1^{c+1}(01)^t$ of step 2: $\mu_2 \propto (0, t, t, c)$. -/
theorem cnt2_altN (c t : ℕ) : cnt 2 (altN (c + 1) t) = vec2 0 t t c := by
  have hw : wd (altN (c + 1) t) = List.replicate (c + 1) true ++ altW t := wd_altN _ _ (by omega)
  funext u
  obtain ⟨x, y, rfl⟩ : ∃ x y, u = ![x, y] := ⟨u 0, u 1, by funext i; fin_cases i <;> rfl⟩
  unfold cnt
  rw [hw]
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    simp only [altW, List.replicate_zero, List.flatten_nil, List.append_nil]
    rw [UCNT2.wins_rep 2 (by norm_num)]
    cases x <;> cases y <;> simp [vec2, List.count_replicate]
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have e1 : List.replicate (c + 1) true ++ altW (t' + 1) =
        List.replicate c true ++ [true] ++ false :: (true :: altW t') := by
      rw [UCNT2.altW_succ, List.replicate_succ']
    rw [e1, UCNT2.wins2_append, ← List.replicate_succ', ← UCNT2.altW_succ,
      List.count_append, List.count_cons, (UCNT2.wins2_altW t').count_eq, UCNT2.wins_rep 2 (by norm_num)]
    cases x <;> cases y <;> simp [vec2, List.count_replicate] <;> omega

/-- Step 0: in the word of an odd number (starting with 1 and ending with 1), the windows $01$ and $10$ occur equally often. -/
theorem cnt2_odd (n : ℕ) (hn : n % 2 = 1) : cnt 2 n ![false, true] = cnt 2 n ![true, false] := by
  have key : ∀ (w : List Bool) (x : Bool),
      (wins 2 (x :: w)).count [true, false] + (if (x :: w).getLast? = some true then 1 else 0) =
        (wins 2 (x :: w)).count [false, true] + (if x = true then 1 else 0) := by
    intro w
    induction w with
    | nil => intro x; rw [UCNT2.wins2_single]; cases x <;> simp
    | cons y w ih =>
      intro x
      have h := ih y
      rw [UCNT2.wins2_cc, List.count_cons, List.count_cons, List.getLast?_cons_cons]
      cases x <;> cases y <;> simp at h ⊢ <;> omega
  have hn0 : n ≠ 0 := by omega
  obtain ⟨x, w, hxw⟩ : ∃ x w, wd n = x :: w := by
    cases h : wd n with
    | nil => have := wd_head n hn0; rw [h] at this; simp at this
    | cons x w => exact ⟨x, w, rfl⟩
  have hx : x = true := by have := wd_head n hn0; rw [hxw] at this; simpa using this
  have hl : (x :: w).getLast? = some true := by rw [← hxw]; exact wd_getLast_odd n hn
  have := key w x
  rw [hl, hx] at this
  simp only [if_true] at this
  unfold cnt
  rw [hxw, hx]
  have e1 : List.ofFn ![false, true] = [false, true] := by decide
  have e2 : List.ofFn ![true, false] = [true, false] := by decide
  rw [e1, e2]
  omega

/-- The word of a positive number contains at least one 1. -/
theorem cnt1_one_pos (n : ℕ) (hn : n ≠ 0) : 1 ≤ cnt 1 n (fun _ => true) := by
  obtain ⟨w, hw⟩ : ∃ w, wd n = true :: w := by
    have h := wd_head n hn
    cases h' : wd n with
    | nil => rw [h'] at h; simp at h
    | cons x w => rw [h'] at h; simp at h; exact ⟨w, by rw [h]⟩
  unfold cnt
  rw [hw, wins_cons 1 true w (by omega), List.count_cons]
  have : List.ofFn (fun _ : Fin 1 => true) = [true] := by decide
  rw [this]
  simp


end Collatz.Buchi.R3.Z50
