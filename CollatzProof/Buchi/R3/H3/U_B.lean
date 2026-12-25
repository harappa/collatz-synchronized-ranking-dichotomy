import CollatzProof.Buchi.R3.H3.Defs

/-!
# Module `U_B` of `R3/H3`: implementation of proposition `H3.r6blk` (from the written proof)

Source: the proof of proposition `H3.r6blk` in the written proof.

Outline:
* Word lemmas: `runCount (L ++ false :: M) = runCount L + runCount M`; leading 0s do not change the number of blocks.
  With `Nat.digits_append_zeroes_append_digits` these give the additivity under separation, `runs_add`.
* Generators: `alt n` ($n$ isolated 1s, $3\,\mathrm{alt}(n) = 4^n - 1$), `7` ($3 \cdot 7 = 21$), `1` ($3$).
* Edges: (b1) from `runs_edge_of` and `runs_pairs_ex`, (b2) from `runs_triple_ex`, (b3) with $x = 2^m - 1$,
  (b4) with $x = \mathrm{alt}(n-1) + 2^{2n-1}$ ($Tx = 7 \cdot 2^{2n-3}$).
* Strong connectivity gives a constant (`runs_const`), and finally `autoWF_X0_all` (threshold `X0 + 1`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi

universe u v

namespace UB

/-! ## Word lemmas -/

theorem runCount_false_cons (X : List Bool) : runCount (false :: X) = runCount X := by
  cases X <;> simp [runCount]

theorem runCount_replicate_false_append (n : ℕ) (M : List Bool) :
    runCount (List.replicate n false ++ M) = runCount M := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.cons_append, runCount_false_cons, ih]

theorem runCount_append_false : ∀ (L M : List Bool),
    runCount (L ++ false :: M) = runCount L + runCount M
  | [], M => by simp [runCount_false_cons, runCount]
  | [true], M => by simp [runCount]; omega
  | [false], M => by simp [runCount_false_cons, runCount]
  | true :: false :: t, M => by
    have ih := runCount_append_false t M
    simp only [List.cons_append, runCount]; omega
  | true :: true :: t, M => by
    have ih := runCount_append_false (true :: t) M
    simp only [List.cons_append] at ih ⊢
    simp only [runCount]; exact ih
  | false :: b :: t, M => by
    have ih := runCount_append_false (b :: t) M
    simp only [List.cons_append] at ih ⊢
    rw [runCount_false_cons, runCount_false_cons]; exact ih

theorem runCount_replicate_true (m : ℕ) (hm : 1 ≤ m) : runCount (List.replicate m true) = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp [runCount]
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [List.replicate_succ, List.replicate_succ]
      rw [List.replicate_succ] at ih
      simp only [runCount]; exact ih hpos

/-! ## Digit lemmas -/

theorem bitsL_length (n : ℕ) : (bitsL n).length = (Nat.digits 2 n).length := by
  simp [bitsL]

theorem bitsL_length_lt (n G : ℕ) (hG : 1 ≤ G) (h : n < 2 ^ (G - 1)) : (bitsL n).length < G := by
  rw [bitsL_length]
  have := (Nat.digits_length_le_iff (b := 2) (k := G - 1) (by norm_num) n).mpr h
  omega

theorem bitsL_add (u v G : ℕ) (hG : (bitsL u).length < G) (hv : 0 < v) :
    bitsL (u + 2 ^ G * v) =
      bitsL u ++ false :: (List.replicate (G - (bitsL u).length - 1) false ++ bitsL v) := by
  rw [bitsL_length] at hG ⊢
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (k := G - (Nat.digits 2 u).length)
    (n := u) (by norm_num) hv
  rw [show (Nat.digits 2 u).length + (G - (Nat.digits 2 u).length) = G by omega] at h
  unfold bitsL
  rw [← h]
  obtain ⟨r, hr⟩ : ∃ r, G - (Nat.digits 2 u).length = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
    (by omega)).symm⟩
  rw [hr, show r + 1 - 1 = r by omega, List.replicate_succ]
  simp [List.map_replicate]

theorem runs_mersenne (m : ℕ) (hm : 1 ≤ m) : runs (2 ^ m - 1) = 1 := by
  unfold runs bitsL
  have h : Nat.digits 2 (2 ^ m - 1) = List.replicate m 1 := by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; simp
      · have h1 := Nat.one_le_two_pow (n := m)
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        rw [Nat.digits_def' (by norm_num) (by omega), List.replicate_succ,
          show (2 ^ (m + 1) - 1) % 2 = 1 by omega, show (2 ^ (m + 1) - 1) / 2 = 2 ^ m - 1 by omega,
          ih hpos]
  rw [h, List.map_replicate]
  simpa using runCount_replicate_true m hm

/-- A chain of alternating 1s: `alt 0 = 0`, `alt (n+1) = 1 + 4 alt n` ($= (4^n - 1)/3$). -/
def alt : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 4 * alt n

theorem alt_three (n : ℕ) : 3 * alt n + 1 = 2 ^ (2 * n) := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    rw [alt, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; norm_num; omega

theorem alt_lt (n : ℕ) : alt n < 2 ^ (2 * n) := by have := alt_three n; omega

theorem alt_odd (n : ℕ) (hn : 1 ≤ n) : alt n % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [alt]; omega

end UB

open UB

/-- B-1: separation (number of blocks). If there is at least one 0 in between, the counts add. -/
theorem runs_add (u v G : ℕ) (hG : (bitsL u).length < G) :
    runs (u + 2 ^ G * v) = runs u + runs v := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp [runs, bitsL, runCount]
  · unfold runs
    rw [bitsL_add u v G hG hv, runCount_append_false, runCount_replicate_false_append]

/-- Multiplying by a power of 2 does not change the number of runs of 1s: $b(2^jn) = b(n)$. -/
theorem runs_two_pow_mul (j n : ℕ) : runs (2 ^ j * n) = runs n := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have h := runs_add 0 n j (by simp [bitsL]; omega)
    simpa [runs, bitsL, runCount] using h

namespace UB

theorem runs_alt (n : ℕ) : runs (alt n) = n := by
  induction n with
  | zero => simp [alt, runs, bitsL, runCount]
  | succ n ih =>
    rw [alt, show (4 : ℕ) = 2 ^ 2 by norm_num, runs_add 1 _ 2 (by decide), ih]
    simp [runs, bitsL, runCount]; omega

theorem runs_three_alt (n : ℕ) (hn : 1 ≤ n) : runs (3 * alt n) = 1 := by
  rw [show 3 * alt n = 2 ^ (2 * n) - 1 by have := alt_three n; omega]
  exact runs_mersenne _ (by omega)

theorem T_odd (x : ℕ) (h : x % 2 = 1) : T x = (3 * x + 1) / 2 := by
  simp [T, h]

theorem T_even (x : ℕ) (h : x % 2 = 0) : T x = x / 2 := by
  simp [T, h]

theorem T_pos (x : ℕ) (hx : 1 ≤ x) : 1 ≤ T x := by
  unfold T; split_ifs <;> omega

end UB

/-- B-3: material for (b1). -/
theorem runs_pairs_ex (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    ∃ w, 1 ≤ w ∧ runs w = n ∧ runs (3 * w) = j := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · refine ⟨alt n, ?_, runs_alt n, runs_three_alt n (by omega)⟩
      have := alt_odd n (by omega); omega
    · obtain ⟨w', hw', hr, hr3⟩ := ih (n - 1) hjpos (by omega)
      refine ⟨1 + 2 ^ 3 * w', by omega, ?_, ?_⟩
      · rw [runs_add 1 w' 3 (by decide), hr]; simp [runs, bitsL, runCount]; omega
      · rw [show 3 * (1 + 2 ^ 3 * w') = 3 + 2 ^ 3 * (3 * w') by ring,
          runs_add 3 _ 3 (by decide), hr3]
        simp [runs, bitsL, runCount]; omega

/-- B-4: material for (b2). -/
theorem runs_triple_ex (n : ℕ) (hn : 1 ≤ n) :
    ∃ w, 1 ≤ w ∧ runs w = n ∧ runs (3 * w) = 3 * n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨7, by norm_num, by decide, by decide⟩
    · obtain ⟨w', hw', hr, hr3⟩ := ih hpos
      refine ⟨7 + 2 ^ 6 * w', by omega, ?_, ?_⟩
      · rw [runs_add 7 w' 6 (by decide), hr]
        rw [show runs 7 = 1 by decide]; omega
      · rw [show 3 * (7 + 2 ^ 6 * w') = 21 + 2 ^ 6 * (3 * w') by ring,
          runs_add 21 _ 6 (by decide), hr3]
        rw [show runs 21 = 3 by decide]; ring

/-- B-5: the edge for `x = 1 + 2^G w` (`G ≥ 4`). -/
theorem runs_edge_of (X0 w : ℕ) (hw : 1 ≤ w) :
    ∃ x, X0 < x ∧ runs x = runs w + 1 ∧ runs (T x) = runs (3 * w) + 1 := by
  set G := X0 + 4 with hGdef
  have hX : X0 < 2 ^ G := by
    have := Nat.lt_two_pow_self (n := G); omega
  set Q := 2 ^ (G - 1) * w with hQ
  have hG2 : 2 ^ G * w = 2 * Q := by
    rw [hQ, ← mul_assoc, ← pow_succ']; congr 2
  have hQ1 : 2 ^ G ≤ 2 ^ G * w := Nat.le_mul_of_pos_right _ hw
  refine ⟨1 + 2 ^ G * w, by omega, ?_, ?_⟩
  · rw [runs_add 1 w G (by simp [bitsL]; omega)]
    simp [runs, bitsL, runCount]; omega
  · rw [T_odd _ (by omega)]
    have e : (3 * (1 + 2 ^ G * w) + 1) / 2 = 2 + 2 ^ (G - 1) * (3 * w) := by
      have : 2 ^ (G - 1) * (3 * w) = 3 * Q := by rw [hQ]; ring
      rw [this]; omega
    rw [e, runs_add 2 _ (G - 1) (by simp [bitsL]; omega)]
    simp [runs, bitsL, runCount]; omega

/-- B-6: (b3) `1 → 2`. -/
theorem runs_edge_up (X0 : ℕ) : ∃ x, X0 < x ∧ runs x = 1 ∧ runs (T x) = 2 := by
  set m := X0 + 2 with hm
  have hX : X0 + 2 < 2 ^ m := Nat.lt_two_pow_self
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1
  have h1 : 2 ≤ 2 ^ (m - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨2 ^ m - 1, by omega, runs_mersenne m (by omega), ?_⟩
  rw [T_odd _ (by omega)]
  have e : (3 * (2 ^ m - 1) + 1) / 2 = (2 ^ (m - 1) - 1) + 2 ^ m * 1 := by omega
  rw [e, runs_add _ 1 m (bitsL_length_lt _ _ (by omega) (by omega)), runs_mersenne _ (by omega)]
  decide

/-- B-7: (b4) `n → 1` (for large `n`). -/
theorem runs_edge_down (X0 : ℕ) :
    ∃ N0, ∀ n, N0 ≤ n → ∃ x, X0 < x ∧ runs x = n ∧ runs (T x) = 1 := by
  refine ⟨X0 + 2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hX : X0 < 2 ^ (2 * m + 1) := by
    have := Nat.lt_two_pow_self (n := 2 * m + 1); omega
  have ha := alt_three m
  have hodd := alt_odd m (by omega)
  have h4 : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [pow_succ]; ring
  refine ⟨alt m + 2 ^ (2 * m + 1) * 1, by omega, ?_, ?_⟩
  · rw [runs_add _ 1 _ (bitsL_length_lt _ _ (by omega) (by
        rw [show 2 * m + 1 - 1 = 2 * m by omega]; exact alt_lt m)), runs_alt]
    rw [show runs 1 = 1 by decide]
  · rw [T_odd _ (by omega)]
    have h3 : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by rw [← pow_succ']; congr 1; omega
    have e : (3 * (alt m + 2 ^ (2 * m + 1) * 1) + 1) / 2 = 2 ^ (2 * m - 1) * 7 := by omega
    rw [e, runs_two_pow_mul]; decide

/-- B-8: strong connectivity gives a constant. -/
theorem runs_const {P : Type v} [PartialOrder P] (F : ℕ → P) (X0 : ℕ)
    (hF : ∀ x, X0 < x → F (runs (T x)) ≤ F (runs x)) : ∀ m, 1 ≤ m → F m = F 1 := by
  let E : ℕ → ℕ → Prop := fun a b => ∃ x, X0 < x ∧ runs x = a ∧ runs (T x) = b
  have hmono : ∀ a b, Relation.ReflTransGen E a b → F b ≤ F a := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | tail _ hbc ih =>
      obtain ⟨x, hx, rfl, rfl⟩ := hbc
      exact (hF x hx).trans ih
  -- (b1): $1 + n \to 1 + j$ ($1 \le j \le n$)
  have b1 : ∀ n j, 1 ≤ j → j ≤ n → E (n + 1) (j + 1) := by
    intro n j hj hjn
    obtain ⟨w, hw, hr, hr3⟩ := runs_pairs_ex n j hj hjn
    obtain ⟨x, hx, h1, h2⟩ := runs_edge_of X0 w hw
    exact ⟨x, hx, by rw [h1, hr], by rw [h2, hr3]⟩
  -- (b2): $1 + n \to 1 + 3n$
  have b2 : ∀ n, 1 ≤ n → E (n + 1) (3 * n + 1) := by
    intro n hn
    obtain ⟨w, hw, hr, hr3⟩ := runs_triple_ex n hn
    obtain ⟨x, hx, h1, h2⟩ := runs_edge_of X0 w hw
    exact ⟨x, hx, by rw [h1, hr], by rw [h2, hr3]⟩
  -- (b3): $1 \to 2$
  have b3 : E 1 2 := runs_edge_up X0
  -- (b4): $n \to 1$ ($n \ge N_0$)
  obtain ⟨N0, hN0⟩ := runs_edge_down X0
  have hpow : ∀ t : ℕ, t ≤ 3 ^ t := by
    intro t
    have h1 := Nat.lt_two_pow_self (n := t)
    have h2 : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by norm_num) t
    omega
  have climb : ∀ t, Relation.ReflTransGen E 2 (3 ^ t + 1) := by
    intro t
    induction t with
    | zero => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen E 2 2)
    | succ t ih =>
      have h := b2 (3 ^ t) (Nat.one_le_pow _ _ (by norm_num))
      rw [show 3 * 3 ^ t = 3 ^ (t + 1) by ring] at h
      exact ih.tail h
  have down : ∀ m, 1 ≤ m → Relation.ReflTransGen E m 1 := by
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2
    · exact .refl
    · have e1 : E m 2 := by
        have := b1 (m - 1) 1 le_rfl (by omega)
        rwa [show m - 1 + 1 = m by omega] at this
      have e2 : E (3 ^ N0 + 1) 1 := by
        obtain ⟨x, hx, h1, h2⟩ := hN0 (3 ^ N0 + 1) (by have := hpow N0; omega)
        exact ⟨x, hx, h1, h2⟩
      exact ((Relation.ReflTransGen.single e1).trans (climb N0)).tail e2
  have up : ∀ m, 1 ≤ m → Relation.ReflTransGen E 1 m := by
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2
    · exact .refl
    · have e3 : E (3 ^ m + 1) m := by
        have := b1 (3 ^ m) (m - 1) (by omega) (by have := hpow m; omega)
        rwa [show m - 1 + 1 = m by omega] at this
      exact ((Relation.ReflTransGen.single b3).trans (climb m)).tail e3
  intro m hm
  exact le_antisymm (hmono _ _ (up m hm)) (hmono _ _ (down m hm))

/-- Every $x \ge 1$ has at least one run of 1s: $b(x) \ge 1$. -/
theorem runs_pos (x : ℕ) (hx : 1 ≤ x) : 1 ≤ runs x := by
  unfold runs
  rw [runCount_eq_elimStep]
  apply elimStep_pos
  have hne : x ≠ 0 := by omega
  have hl := Nat.getLast_digit_ne_zero 2 hne
  have hmem := List.getLast_mem ((Nat.digits_ne_nil_iff_ne_zero (b := 2)).mpr hne)
  have hlt := Nat.digits_lt_base (by norm_num : 1 < 2) hmem
  unfold bitsL
  rw [List.mem_map]
  exact ⟨_, hmem, by simp; omega⟩

/-- **Proposition `H3.r6blk`**. -/
theorem r6blk : r6blk_stmt.{u, v} := by
  intro τ _ k hk R N hN htrans hwf P _ F X0 hdesc
  have hF : ∀ x, X0 < x → F (runs (T x)) ≤ F (runs x) := fun x hx =>
    (hdesc x hx).elim le_of_lt (fun h => h.1.le)
  have hc := runs_const F X0 hF
  apply Collatz.Buchi.AutoWFWindow.autoWF_X0_all hk hN htrans hwf (X0 + 1)
  intro n hn
  have h1 : F (runs (T n)) = F (runs n) := by
    rw [hc _ (runs_pos _ (T_pos n (by omega))), hc _ (runs_pos n (by omega))]
  rcases hdesc n (by omega) with h | h
  · rw [h1] at h; exact absurd h (lt_irrefl _)
  · exact h.2

end Collatz.Buchi.R3.H3
