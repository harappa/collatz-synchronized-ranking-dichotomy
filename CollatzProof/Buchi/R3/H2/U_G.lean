import CollatzProof.Buchi.R3.H2.Defs

/-!
# Implementation of module `U_G` (optional): the remark [rankings and orders]

Internal lemmas are in `Collatz.Buchi.R3.H2.UG`.

The lemma `mersenne_of_agree` of the upstream `U_B` is not used; a lemma `UG.iter_agree` with the same role (a map that agrees with `T` on `3 \bmod 4`
agrees with `T` for the first `a - 1` steps of the orbit of `2^a - 1`) is proved here (to keep the axioms the standard three).

Outline (as in the remark of the written proof): use `excursion_bound` (`General.lean`) with `F = {0,1,2}`, `c = 5` ($f$) or `2` ($g$),
`n = 2^a - 1`, `j = a - 1`, and derive a contradiction between `2 \cdot 3^{a-1} - 1 < K 2^a` and `exists_three_pow_gt (3K)`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H2

open Collatz.Buchi Collatz.SyncDicho Collatz.Buchi.R3.F34

universe u

namespace UG

lemma fMap_agree (n : ℕ) (hn : n % 4 = 3) : fMap n = T n := by
  unfold fMap T
  have h2 : n % 2 ≠ 0 := by omega
  simp only [h2, hn, ↓reduceIte]

lemma gMap_agree (n : ℕ) (hn : n % 4 = 3) : gMap n = T n := by
  unfold gMap T
  have h2 : n % 2 ≠ 0 := by omega
  simp only [h2, hn, ↓reduceIte]

/-- A map that agrees with `T` on `3 \bmod 4` agrees with `T` for the first `a - 1` steps of the orbit of `2^a - 1`. -/
lemma iter_agree (h : ℕ → ℕ) (hag : ∀ n, n % 4 = 3 → h n = T n) (a : ℕ) :
    ∀ j, j + 1 ≤ a → h^[j] (2 ^ a - 1) = T^[j] (2 ^ a - 1) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    apply hag
    rw [T_iter_mersenne a j (by omega)]
    have e : 3 ^ j * 2 ^ (a - j) = 4 * (3 ^ j * 2 ^ (a - j - 2)) := by
      have : a - j = (a - j - 2) + 2 := by omega
      rw [this, pow_add]
      have : a - j - 2 + 2 - 2 = a - j - 2 := by omega
      rw [this]
      ring
    have hp : 1 ≤ 3 ^ j * 2 ^ (a - j - 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega

/-- The argument of the remark in the written proof: if `n ≤ c h(n)` and `h = T` on `3 \bmod 4`, then a `Φ` with automatic graph cannot descend at every step for `n > 2`. -/
lemma no_rank {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ}
    (hM : GraphRecognizedBy k Φ M) (h : ℕ → ℕ) {c : ℕ} (hc : 1 ≤ c) (H2 : ∀ n, n ≤ c * h n)
    (hag : ∀ n, n % 4 = 3 → h n = T n) : ¬ ∀ n, 2 < n → Φ (h n) < Φ n := by
  intro hdesc
  have H1 : ∀ n, n ∉ ({0, 1, 2} : Finset ℕ) → Φ (h n) < Φ n := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact hdesc n (by omega)
  set S := k ^ Fintype.card σ with hS
  set K := S * (k * (S * (k + 1)) + 1) with hK
  obtain ⟨a, ha, hbig⟩ := exists_three_pow_gt (3 * K)
  have hout : ∀ i, i < a - 1 → h^[i] (2 ^ a - 1) ∉ ({0, 1, 2} : Finset ℕ) := by
    intro i hi
    rw [iter_agree h hag a i (by omega)]
    have := two_pow_le_T_iter a i (by omega)
    have h4 : 4 ≤ 2 ^ a := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have hb := excursion_bound hk hM h {0, 1, 2} hc H1 H2 (2 ^ a - 1) (a - 1) hout
  rw [iter_agree h hag a (a - 1) (by omega), T_iter_mersenne a (a - 1) (by omega)] at hb
  rw [← hS] at hb
  have e1 : a - (a - 1) = 1 := by omega
  rw [e1, pow_one] at hb
  have e3 : 3 ^ a = 3 * 3 ^ (a - 1) := by
    have : a = (a - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  rw [e3] at hbig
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
  have e4 : 3 * K * 2 ^ a = 3 * (K * 2 ^ a) := by ring
  rw [e4] at hbig
  omega

end UG

open UG in
theorem remRank : remRank_stmt.{u} := by
  have H5 : ∀ n : ℕ, n ≤ 5 * fMap n := by
    intro n; unfold fMap; split_ifs <;> omega
  have H2g : ∀ n : ℕ, n ≤ 2 * gMap n := by
    intro n
    unfold gMap bitLen
    have := Nat.lt_base_pow_length_digits (b := 2) (m := n) (by norm_num)
    split_ifs <;> omega
  refine ⟨H5, fun h => absurd (h 5) (by decide), H2g, ?_, ?_⟩
  · intro σ _ k hk Φ M hM
    exact no_rank hk hM fMap (by norm_num) H5 fMap_agree
  · intro σ _ k hk Φ M hM
    exact no_rank hk hM gMap (by norm_num) H2g gMap_agree

end Collatz.Buchi.R3.H2
