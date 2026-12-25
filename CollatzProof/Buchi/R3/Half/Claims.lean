-- Namespace: Collatz.Buchi.R3.Half.
import CollatzProof.Buchi.R3.Z50.Defs
import Mathlib.Data.Nat.Size

set_option autoImplicit false

namespace Collatz.Buchi.R3.Half.Claims
open Collatz.Buchi Collatz.Buchi.R3.Z50

/-- `claimA_stmt` in the form with the map as an argument (`claimA_map T = claimA_stmt` holds by `rfl`). -/
def claimA_map (f : ℕ → ℕ) : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ 5 →
    ∀ R : ((Fin b → Bool) → ℕ) → ((Fin b → Bool) → ℕ) → Prop,
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n → R (cnt b (f n)) (cnt b n)

/-- `claimB_stmt` in the form with the map as an argument (`claimB_map T = claimB_stmt` holds by `rfl`). -/
def claimB_map (f : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, d ≤ 1 →
    ∀ Ψ : ((Fin (d + 1) → Bool) → ℝ) → ℝ,
      (∀ p ∈ Minv d, ContinuousWithinAt Ψ (Splx (d + 1)) p) →
      ∀ r : ℕ, 1 ≤ r →
        ¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n →
          ∃ s : ℕ, 1 ≤ s ∧ s ≤ r ∧ Ψ (mu (d + 1) (f^[s] n)) < Ψ (mu (d + 1) n)

/-! ## (i) `claimA_stmt` becomes false when the map is replaced by ⌊n/2⌋ (b = 1, the relation is < on the total window count) -/

theorem wins1_count (w : List Bool) :
    (wins 1 w).count [false] + (wins 1 w).count [true] = w.length := by
  induction w with
  | nil => simp [wins]
  | cons a w ih =>
    have h : wins 1 (a :: w) = [a] :: wins 1 w := by simp [wins]
    rw [h]
    cases a <;> simp <;> omega

theorem wd_half_length (n : ℕ) (hn : 1 ≤ n) : (wd (n / 2)).length + 1 = (wd n).length := by
  simp only [wd, List.length_reverse]
  rw [← Nat.div2_val, Nat.div2_bits_eq_tail, List.length_tail, Nat.size_eq_bits_len]
  have := Nat.size_pos.mpr (show 0 < n by omega)
  omega

theorem not_claimA_half : ¬ claimA_map (fun n => n / 2) := by
  intro h
  have key : ∀ m, cnt 1 m (fun _ => false) + cnt 1 m (fun _ => true) = (wd m).length := by
    intro m
    have e0 : List.ofFn (fun _ : Fin 1 => false) = [false] := rfl
    have e1 : List.ofFn (fun _ : Fin 1 => true) = [true] := rfl
    simp only [cnt, e0, e1]
    exact wins1_count _
  apply h 1 le_rfl (by norm_num)
    (fun x y => x (fun _ => false) + x (fun _ => true) < y (fun _ => false) + y (fun _ => true))
    (fun _ _ _ h1 h2 => lt_trans h1 h2) (fun _ => lt_irrefl _)
  refine ⟨0, fun n hn => ?_⟩
  show cnt 1 (n / 2) (fun _ => false) + cnt 1 (n / 2) (fun _ => true) <
    cnt 1 n (fun _ => false) + cnt 1 n (fun _ => true)
  rw [key, key]
  have := wd_half_length n hn
  omega

/-! ## (ii) `claimB_stmt` remains true when the map is replaced by ⌊n/2⌋ (μ is constant at the points 2^a - 1) -/

theorem bits_mersenne : ∀ a : ℕ, Nat.bits (2 ^ a - 1) = List.replicate a true
  | 0 => by simp
  | a + 1 => by
    have h : 2 ^ (a + 1) - 1 = Nat.bit true (2 ^ a - 1) := by
      rw [Nat.bit_true_apply, pow_succ]
      have := Nat.one_le_two_pow (n := a)
      omega
    rw [h, Nat.bits_append_bit _ _ (fun _ => rfl), bits_mersenne a]
    rfl

theorem wins_rep_count (b : ℕ) (hb : 1 ≤ b) (l : List Bool) :
    ∀ a : ℕ, (wins b (List.replicate a true)).count l =
      if l = List.replicate b true then a + 1 - b else 0
  | 0 => by simp [wins]; intro _; omega
  | a + 1 => by
    rw [List.replicate_succ]
    by_cases hba : b ≤ a + 1
    · have hw : wins b (true :: List.replicate a true) =
          List.replicate b true :: wins b (List.replicate a true) := by
        simp only [wins, List.length_replicate, if_pos hba]
        rw [← List.replicate_succ, List.take_replicate, Nat.min_eq_left hba]
      rw [hw, List.count_cons, wins_rep_count b hb l a]
      by_cases hl : l = List.replicate b true
      · subst hl; simp; omega
      · simp only [if_neg hl, beq_iff_eq]
        have : ¬ List.replicate b true = l := fun h => hl h.symm
        simp [this]
    · have hw : wins b (true :: List.replicate a true) = [] := by
        simp only [wins, List.length_replicate, if_neg hba]
      rw [hw]
      simp only [List.count_nil]
      split_ifs <;> omega

theorem mu_mersenne (b : ℕ) (hb : 1 ≤ b) (a : ℕ) (ha : b ≤ a) (u : Fin b → Bool) :
    mu b (2 ^ a - 1) u = if List.ofFn u = List.replicate b true then 1 else 0 := by
  simp only [mu, cnt, wd, bits_mersenne, List.reverse_replicate, List.length_replicate,
    wins_rep_count b hb]
  split_ifs with h
  · have : (0 : ℝ) < ((a + 1 - b : ℕ) : ℝ) := by exact_mod_cast (show 0 < a + 1 - b by omega)
    field_simp
  · simp

theorem iter_half (a : ℕ) : ∀ s, s ≤ a → (fun n => n / 2)^[s] (2 ^ a - 1) = 2 ^ (a - s) - 1
  | 0 => fun _ => by simp
  | s + 1 => fun hs => by
    rw [Function.iterate_succ_apply', iter_half a s (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, a - s = k + 1 := ⟨a - s - 1, by omega⟩
    rw [hk, show a - (s + 1) = k by omega, pow_succ]
    have := Nat.one_le_two_pow (n := k)
    show (2 ^ k * 2 - 1) / 2 = 2 ^ k - 1
    omega

theorem claimB_half : claimB_map (fun n => n / 2) := by
  intro d hd Ψ _ r _ ⟨N0, hN⟩
  have ha : N0 < 2 ^ (N0 + r + 2) - 1 := by
    have := Nat.lt_two_pow_self (n := N0 + r + 2)
    omega
  obtain ⟨s, _, hsr, hlt⟩ := hN _ ha
  rw [iter_half _ s (by omega)] at hlt
  have he : mu (d + 1) (2 ^ (N0 + r + 2 - s) - 1) = mu (d + 1) (2 ^ (N0 + r + 2) - 1) := by
    funext u
    rw [mu_mersenne _ (by omega) _ (by omega), mu_mersenne _ (by omega) _ (by omega)]
  rw [he] at hlt
  exact lt_irrefl _ hlt

/-! ## (iii) `claimB_stmt` becomes false when the map is replaced by 2n (b = 1, Ψ(p) = p(1), r = 1): a check that `claimB_stmt` does depend on the map -/

theorem wins1_snoc_false (w : List Bool) :
    (wins 1 (w ++ [false])).count [true] = (wins 1 w).count [true] := by
  induction w with
  | nil => simp [wins]
  | cons a w ih =>
    have h1 : wins 1 (a :: w ++ [false]) = [a] :: wins 1 (w ++ [false]) := by simp [wins]
    have h2 : wins 1 (a :: w) = [a] :: wins 1 w := by simp [wins]
    rw [List.cons_append] at h1
    rw [List.cons_append, h1, h2, List.count_cons, List.count_cons, ih]

theorem wins1_count_true (w : List Bool) : (wins 1 w).count [true] = w.count true := by
  induction w with
  | nil => simp [wins]
  | cons a w ih =>
    have h : wins 1 (a :: w) = [a] :: wins 1 w := by simp [wins]
    rw [h, List.count_cons, List.count_cons, ih]
    cases a <;> simp

theorem true_mem_bits : ∀ n : ℕ, 1 ≤ n → true ∈ Nat.bits n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk0 : k ≠ 0 := by omega
      have : n = 2 * k := by omega
      rw [this, Nat.bit0_bits k hk0]
      exact List.mem_cons_of_mem _ (ih k (by omega) (by omega))
    · have : n = Nat.bit true k := by rw [Nat.bit_true_apply]; omega
      rw [this, Nat.bits_append_bit _ _ (fun _ => rfl)]
      exact List.mem_cons_self

/-- For 2n the proportion of 1s strictly decreases (n ≥ 1). -/
theorem double_decrease (n : ℕ) (hn : 0 < n) :
    mu 1 (2 * n) (fun _ => true) < mu 1 n (fun _ => true) := by
  have hn0 : n ≠ 0 := by omega
  have e1 : List.ofFn (fun _ : Fin 1 => true) = [true] := rfl
  have hwd : wd (2 * n) = wd n ++ [false] := by
    simp only [wd, Nat.bit0_bits n hn0, List.reverse_cons]
  simp only [mu, cnt, e1, hwd, List.length_append, List.length_singleton]
  have hc : 0 < (wins 1 (wd n)).count [true] := by
    rw [wins1_count_true, wd, List.count_reverse]
    exact List.count_pos_iff.mpr (true_mem_bits n (by omega))
  have hL : 0 < (wd n).length := by
    have := List.count_le_length (a := true) (l := wd n)
    rw [wins1_count_true] at hc
    omega
  set c := (wins 1 (wd n)).count [true]
  set L := (wd n).length
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hc2 : ((wins 1 (wd n ++ [false])).count [true] : ℝ) = c := by
    exact_mod_cast wins1_snoc_false (wd n)
  rw [show L + 1 + 1 - 1 = L + 1 by omega, show L + 1 - 1 = L by omega]
  push_cast
  erw [hc2]
  rw [div_lt_div_iff_of_pos_left hcR (by linarith) hLR]
  linarith

theorem not_claimB_double : ¬ claimB_map (fun n => 2 * n) := by
  intro h
  apply h 0 (by norm_num) (fun p => p (fun _ => true))
    (fun _ _ => (continuous_apply _).continuousWithinAt) 1 le_rfl
  exact ⟨0, fun n hn => ⟨1, le_rfl, le_rfl, by simpa using double_decrease n hn⟩⟩

/-- The conjunct (I) of the corollaries of `claimA_stmt` is also false for 2n (Ψ(p) = p(1)). -/
theorem not_claimA_I_double :
    ∃ Ψ : ((Fin 1 → Bool) → ℝ) → ℝ, ∃ N0 : ℕ, ∀ n : ℕ, N0 < n → Ψ (mu 1 (2 * n)) < Ψ (mu 1 n) :=
  ⟨fun p => p (fun _ => true), 0, fun n hn => double_decrease n hn⟩


/-! ## (iv) The two corollaries of `claimA_stmt` in the form with the map as an argument, and the contrast at ⌊n/2⌋ -/

def claimA_real_map (f : ℕ → ℕ) : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ 5 → ∀ Φ : ((Fin b → Bool) → ℕ) → ℝ,
    ¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n → Φ (cnt b (f n)) < Φ (cnt b n)

def claimA_IE_map (f : ℕ → ℕ) : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ 5 → ∀ Ψ : ((Fin b → Bool) → ℝ) → ℝ,
    (¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n → Ψ (mu b (f n)) < Ψ (mu b n)) ∧
    (¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n →
      ((wd (f n)).length : ℝ) * Ψ (mu b (f n)) < ((wd n).length : ℝ) * Ψ (mu b n))

example : claimA_real_map T = claimA_real_stmt := rfl
example : claimA_IE_map T = claimA_IE_stmt := rfl

theorem not_claimA_real_half : ¬ claimA_real_map (fun n => n / 2) := by
  intro h
  have key : ∀ m, cnt 1 m (fun _ => false) + cnt 1 m (fun _ => true) = (wd m).length := by
    intro m
    have e0 : List.ofFn (fun _ : Fin 1 => false) = [false] := rfl
    have e1 : List.ofFn (fun _ : Fin 1 => true) = [true] := rfl
    simp only [cnt, e0, e1]
    exact wins1_count _
  apply h 1 le_rfl (by norm_num) (fun x => ((x (fun _ => false) + x (fun _ => true) : ℕ) : ℝ))
  refine ⟨0, fun n hn => ?_⟩
  show ((cnt 1 (n / 2) (fun _ => false) + cnt 1 (n / 2) (fun _ => true) : ℕ) : ℝ) <
    ((cnt 1 n (fun _ => false) + cnt 1 n (fun _ => true) : ℕ) : ℝ)
  rw [key, key]
  have := wd_half_length n hn
  exact_mod_cast (show (wd (n / 2)).length < (wd n).length by omega)

/-- The conjunct (E) is false at ⌊n/2⌋ (Ψ ≡ 1, V = ℓ). Hence `claimA_IE_map (·/2)` is false. -/
theorem not_claimA_IE_half : ¬ claimA_IE_map (fun n => n / 2) := by
  intro h
  apply (h 1 le_rfl (by norm_num) (fun _ => 1)).2
  refine ⟨0, fun n hn => ?_⟩
  simp only [mul_one]
  have := wd_half_length n hn
  exact_mod_cast (show (wd (n / 2)).length < (wd n).length by omega)

/-- Only the conjunct (I) remains true at ⌊n/2⌋ (μ is constant at the points 2^a - 1). -/
theorem claimA_I_half (b : ℕ) (hb : 1 ≤ b) (Ψ : ((Fin b → Bool) → ℝ) → ℝ) :
    ¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n → Ψ (mu b (n / 2)) < Ψ (mu b n) := by
  rintro ⟨N0, hN⟩
  have ha : N0 < 2 ^ (N0 + b + 1) - 1 := by
    have := Nat.lt_two_pow_self (n := N0 + b + 1)
    omega
  have hlt := hN _ ha
  have h1 := iter_half (N0 + b + 1) 1 (by omega)
  simp only [Function.iterate_one] at h1
  rw [h1] at hlt
  have he : mu b (2 ^ (N0 + b + 1 - 1) - 1) = mu b (2 ^ (N0 + b + 1) - 1) := by
    funext u
    rw [mu_mersenne _ hb _ (by omega), mu_mersenne _ hb _ (by omega)]
  rw [he] at hlt
  exact lt_irrefl _ hlt

/-! ## Connection with the statements (the accompanying paper cites these names) -/

/-- The statement `claimB_stmt` is the value at $T$ of the form with the map as an argument (by definition). -/
theorem claimB_map_T_iff : claimB_map T ↔ claimB_stmt := Iff.rfl

/-- The statement `claimA_stmt` is the value at $T$ of the form with the map as an argument (by definition). -/
theorem claimA_map_T_iff : claimA_map T ↔ claimA_stmt := Iff.rfl

/-- The conjunct (I) of `claimA_stmt`'s corollary `claimA_IE_stmt`, with the map replaced by $\lfloor n/2\rfloor$, is true (for every $b \ge 1$).
The whole conjunction (including (E)) is false at $\lfloor n/2\rfloor$ (`not_claimA_IE_half`). -/
theorem claimA_I_half_all : ∀ b : ℕ, 1 ≤ b → b ≤ 5 → ∀ Ψ : ((Fin b → Bool) → ℝ) → ℝ,
    ¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 < n → Ψ (mu b (n / 2)) < Ψ (mu b n) :=
  fun b hb _ Ψ => claimA_I_half b hb Ψ

end Collatz.Buchi.R3.Half.Claims
