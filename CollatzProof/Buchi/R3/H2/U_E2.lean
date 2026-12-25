import CollatzProof.Buchi.R3.H2.Defs

/-!
# Implementation of module `U_E2`: the remark [The Collatz map]

Internal lemmas are in `Collatz.Buchi.R3.H2.UE2`.

* `gT_step`: the branch `(1,0,2)` of class 0 is `n/2`, the branch `(3,1,2)` of class 1 is `(3n+1)/2` (integer division and `toNat`).
* `rem46`: both classes are active, so nothing halts. Since `d = 2` there is no neutral cycle (`noNeutral_of_two_le_d`).
  Since `M / d = 1`, all edges are present. The loop `1 → 1` has `A = 3 > 2 = D`, so (c) does not hold, and
  by `condB_to_condC`, `condA_to_condB` neither do (b) and (a).
* `rem46_C`: add `0` to the exceptional set `F`, and apply `excursion_bound` (`General.lean`, `f = T`, `c = 2`)
  for `a` steps to the orbit of `2^a - 1`. `a` is taken with `2^a - 1 > max F` and `3^a - 1` exceeding the bound.
* `rem46_plain`: from `rem46_C` (finiteness of the fibres is not used).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H2

open Collatz.Buchi Collatz.SyncDicho Collatz.Buchi.R3.F34

universe u

namespace UE2

lemma br_cls (n : ℕ) :
    gT.br (gT.cls n) = if n % 2 = 0 then some ⟨1, 0, 2⟩ else some ⟨3, 1, 2⟩ := rfl

lemma activeClass (s : Fin 2) : gT.ActiveClass s := by
  fin_cases s <;> simp [FMap.ActiveClass, gT]

lemma edge (s t : Fin 2) : gT.Edge s t := by
  fin_cases s <;> fin_cases t <;> simp [FMap.Edge, FMap.ActiveClass, gT, Int.modEq_one]

lemma closedWalk : gT.ClosedWalk 1 (fun _ => 1) := ⟨le_rfl, rfl, fun _ _ => edge 1 1⟩

lemma prodA : gT.prodA 1 (fun _ => 1) = 3 := by
  simp [FMap.prodA, FMap.coefA, gT]

lemma prodD : gT.prodD 1 (fun _ => 1) = 2 := by
  simp [FMap.prodD, FMap.coefD, gT]

lemma not_condC : ¬ gT.CondC := by
  intro h
  have := h 1 _ closedWalk
  rw [prodA, prodD] at this
  omega

lemma not_condB : ¬ gT.CondB := fun h => not_condC (FMap.condB_to_condC gT h)

lemma not_condA : ¬ gT.CondA := fun h => not_condB (FMap.condA_to_condB gT h)

lemma noNeutral : gT.NoNeutral := by
  apply FMap.noNeutral_of_two_le_d
  intro s β h
  fin_cases s <;> simp [gT] at h <;> subst h <;> rfl

/-- `K 2^a < 3^a - 1` is closed upward in `a`. -/
lemma three_pow_gt_succ (K a : ℕ) (h : K * 2 ^ a < 3 ^ a - 1) :
    K * 2 ^ (a + 1) < 3 ^ (a + 1) - 1 := by
  have e1 : K * 2 ^ (a + 1) = 2 * (K * 2 ^ a) := by ring
  have e2 : 3 ^ (a + 1) = 3 * 3 ^ a := by ring
  rw [e1, e2]
  omega

lemma three_pow_gt_add (K a : ℕ) (h : K * 2 ^ a < 3 ^ a - 1) :
    ∀ b, K * 2 ^ (a + b) < 3 ^ (a + b) - 1 := by
  intro b
  induction b with
  | zero => simpa using h
  | succ b ih => rw [← Nat.add_assoc]; exact three_pow_gt_succ K _ ih

/-- An `a ≥ 2` with `2^a - 1 > B` and `K 2^a < 3^a - 1`. -/
lemma exists_a (K B : ℕ) : ∃ a, 2 ≤ a ∧ B < 2 ^ a - 1 ∧ K * 2 ^ a < 3 ^ a - 1 := by
  obtain ⟨a0, ha0, h0⟩ := exists_three_pow_gt K
  refine ⟨a0 + (B + 1), by omega, ?_, three_pow_gt_add K a0 h0 (B + 1)⟩
  have h1 : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (B + 1) ≤ 2 ^ (a0 + (B + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end UE2

open UE2 in
theorem gT_step (n : ℕ) : gT.step n = T n := by
  unfold FMap.step
  rw [br_cls]
  unfold T
  by_cases h : n % 2 = 0
  · simp only [h, ↓reduceIte]
    push_cast
    omega
  · simp only [h, ↓reduceIte]
    push_cast
    omega

open UE2 in
theorem rem46 : rem46_stmt := by
  refine ⟨gT_step, ?_, ?_, noNeutral, edge, closedWalk, prodA, prodD, not_condC, not_condA, not_condB⟩
  · intro n
    exact ⟨fun h => h.1, fun h => ⟨h, activeClass _⟩⟩
  · rintro x ⟨j, -, hj⟩
    rw [br_cls] at hj
    split_ifs at hj

open UE2 in
theorem rem46_C : rem46_C_stmt.{u} := by
  intro σ _ k hk Φ M hM ⟨F, hdesc⟩
  set F' : Finset ℕ := insert 0 F with hF'
  have H1 : ∀ n, n ∉ F' → Φ (T n) < Φ n := by
    intro n hn
    rw [hF', Finset.mem_insert, not_or] at hn
    exact hdesc n (by omega) hn.2
  have H2 : ∀ n, n ≤ 2 * T n := by intro n; unfold T; split_ifs <;> omega
  set S := k ^ Fintype.card σ with hS
  set K := S * (k * (S * (k + 1)) + 1) with hK
  obtain ⟨a, ha, hB, hbig⟩ := exists_a K (F'.sup id)
  have hout : ∀ i, i < a → T^[i] (2 ^ a - 1) ∉ F' := by
    intro i hi hmem
    have h1 := two_pow_le_T_iter a i (by omega)
    have h2 : T^[i] (2 ^ a - 1) ≤ F'.sup id := Finset.le_sup (f := id) hmem
    omega
  have hb := excursion_bound hk hM T F' (by norm_num) H1 H2 (2 ^ a - 1) a hout
  rw [T_iter_mersenne a a le_rfl] at hb
  simp only [Nat.sub_self, pow_zero, mul_one] at hb
  rw [← hS] at hb
  have hn1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have e : k * (2 ^ a - 1) + 1 ≤ (k + 1) * 2 ^ a := by
    have : k * (2 ^ a - 1) ≤ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith
  have hKbound : S * (k * (S * (k * (2 ^ a - 1) + 1)) + 1) ≤ K * 2 ^ a := by
    have e2 : S * (k * (2 ^ a - 1) + 1) ≤ S * (k + 1) * 2 ^ a := by
      calc S * (k * (2 ^ a - 1) + 1) ≤ S * ((k + 1) * 2 ^ a) := Nat.mul_le_mul_left _ e
        _ = S * (k + 1) * 2 ^ a := by ring
    calc S * (k * (S * (k * (2 ^ a - 1) + 1)) + 1)
        ≤ S * (k * (S * (k + 1) * 2 ^ a) + 2 ^ a) := by
          apply Nat.mul_le_mul_left; apply Nat.add_le_add _ hn1
          exact Nat.mul_le_mul_left _ e2
      _ = K * 2 ^ a := by rw [hK]; ring
  omega

theorem rem46_plain : rem46_plain_stmt.{u} := by
  intro σ _ k hk Φ M hM _
  exact rem46_C hk hM

end Collatz.Buchi.R3.H2
