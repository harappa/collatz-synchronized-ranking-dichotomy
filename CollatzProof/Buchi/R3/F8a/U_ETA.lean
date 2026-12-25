/-
Module `U_ETA` of `R3/F8a` (the lemma of module `U_ETA` in the written proof and part (ii) of the top-splice lemma (module `U_TSPL`): the carry $\eta$ of a cut from the top).
-/
import CollatzProof.Buchi.R3.F8a.Defs
import CollatzProof.Buchi.R3.F3.U_CAR
import CollatzProof.Buchi.R3.F3.U_CMP

set_option autoImplicit false

namespace Collatz.Buchi.R3.F8a

open Collatz.Buchi Collatz.Buchi.R3.F22a Collatz.Buchi.R3.F3

theorem dlt_exp {k l y : ℕ} (hk : 2 ≤ k) (hy : 0 < y) (hl1 : l ≤ ell k y) (hl2 : l ≤ ell k (T y)) :
    dlt k y + (ell k y - l) = (ell k (T y) - l) + 1 := by
  have := ell_le_T hk hy
  unfold dlt; omega

theorem dlt_le {k y : ℕ} (hk : 2 ≤ k) (hy : 0 < y) : dlt k y ≤ 2 := by
  have := ell_T_le hk hy
  unfold dlt; omega

theorem one_le_dlt_of_odd {k y : ℕ} (hy : y % 2 = 1) : 1 ≤ dlt k y := by
  have hT : y ≤ T y := by unfold T; rw [if_neg (by omega)]; omega
  have := Nat.le_digits_len_le k y (T y) hT
  unfold dlt ell; omega

/-- The identity of the lemma of module `U_ETA` in the written proof (times $k$): $k^{c_t(\lambda)}\cdot k\eta_t(\lambda) = k(a_t\mathrm{Lo}_t(\lambda) + b_t - 2\mathrm{Lo}_{t+1}(\lambda))$. -/
theorem Veta_key {k l y : ℕ} (hk : 2 ≤ k) (hy : 0 < y) (hl1 : l ≤ ell k y) (hl2 : l ≤ ell k (T y)) :
    (k : ℤ) ^ (ell k y - l) * Veta k l y =
      (k : ℤ) * ((aT y : ℤ) * (LoT k l y : ℤ) + ((y % 2 : ℕ) : ℤ) - 2 * (LoT k l (T y) : ℤ)) := by
  have ey := cast_div_add_mod y (k ^ (ell k y - l))
  have ez := cast_div_add_mod (T y) (k ^ (ell k (T y) - l))
  simp only [Nat.cast_pow] at ey ez
  have e2 : (2 : ℤ) * (T y : ℤ) = (aT y : ℤ) * (y : ℤ) + ((y % 2 : ℕ) : ℤ) := by
    have := congrArg (Nat.cast : ℕ → ℤ) (two_T y)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using this
  have hpow : (k : ℤ) ^ dlt k y * (k : ℤ) ^ (ell k y - l) = (k : ℤ) ^ (ell k (T y) - l) * (k : ℤ) := by
    rw [← pow_add, dlt_exp hk hy hl1 hl2, pow_succ]
  unfold Veta HiT LoT
  linear_combination (2 * ((T y / k ^ (ell k (T y) - l) : ℕ) : ℤ)) * hpow + 2 * (k : ℤ) * ez -
    (aT y : ℤ) * (k : ℤ) * ey + (k : ℤ) * e2

theorem bound_of_mul {P X V A B : ℤ} (hP : 0 < P) (h : P * V = X) (hA : P * A < X) (hB : X < P * B) :
    A < V ∧ V < B :=
  ⟨lt_of_mul_lt_mul_left (h ▸ hA) hP.le, lt_of_mul_lt_mul_left (h ▸ hB) hP.le⟩

/-- The set of values of the lemma of module `U_ETA` in the written proof. -/
theorem Veta_mem {k l y : ℕ} (hk : 2 ≤ k) (hy : 0 < y) (hl1 : l ≤ ell k y) (hl2 : l ≤ ell k (T y)) :
    Veta k l y ∈ Seta k (dlt k y) := by
  have key := Veta_key hk hy hl1 hl2
  have hle := ell_le_T hk hy
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  have hP0 : 0 < k ^ (ell k y - l) := pow_pos (by omega) _
  have hLo : LoT k l y < k ^ (ell k y - l) := Nat.mod_lt _ hP0
  have hLo' : LoT k l (T y) < k ^ (ell k (T y) - l) := Nat.mod_lt _ (pow_pos (by omega) _)
  have hLoZ : ((LoT k l y : ℕ) : ℤ) < (k : ℤ) ^ (ell k y - l) := by exact_mod_cast hLo
  have hLoZ' : ((LoT k l (T y) : ℕ) : ℤ) < (k : ℤ) ^ (ell k (T y) - l) := by exact_mod_cast hLo'
  have hLo0 : (0 : ℤ) ≤ ((LoT k l y : ℕ) : ℤ) := by positivity
  have hLo0' : (0 : ℤ) ≤ ((LoT k l (T y) : ℕ) : ℤ) := by positivity
  have hPZ : (0 : ℤ) < (k : ℤ) ^ (ell k y - l) := by positivity
  -- $aLo + b < 3k^c$ and $aLo + b \ge 0$
  have hX : (aT y : ℤ) * (LoT k l y : ℤ) + ((y % 2 : ℕ) : ℤ) < 3 * (k : ℤ) ^ (ell k y - l) ∧
      (0 : ℤ) ≤ (aT y : ℤ) * (LoT k l y : ℤ) + ((y % 2 : ℕ) : ℤ) := by
    rcases Nat.mod_two_eq_zero_or_one y with hb | hb
    · simp only [aT, hb]; push_cast; constructor <;> linarith
    · simp only [aT, hb]; push_cast; constructor <;> linarith
  unfold Veta at key ⊢
  rcases (show dlt k y = 0 ∨ dlt k y = 1 ∨ dlt k y = 2 by have := dlt_le hk hy; omega) with h0 | h1 | h2
  · -- $\varepsilon = -1$: $y$ is even, $c \ge 1$
    have hb : y % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one y with hb | hb
      · exact hb
      · have := one_le_dlt_of_odd (k := k) hb; omega
    have hc : ell k y - l = (ell k (T y) - l) + 1 := by unfold dlt at h0; omega
    rw [h0, pow_zero] at key ⊢
    rw [show Seta k 0 = Finset.Icc (-1) ((k : ℤ) - 1) by simp [Seta], Finset.mem_Icc]
    rw [hc, pow_succ] at key hLoZ
    simp only [aT, hb] at key ⊢
    push_cast at key ⊢
    have hQ : (0 : ℤ) < (k : ℤ) ^ (ell k (T y) - l) := by positivity
    have e : (k : ℤ) ^ (ell k (T y) - l) * (2 * 1 * ((HiT k l (T y) : ℕ) : ℤ) - 1 * (k : ℤ) * ((HiT k l y : ℕ) : ℤ)) =
        ((LoT k l y : ℕ) : ℤ) - 2 * ((LoT k l (T y) : ℕ) : ℤ) := by
      apply mul_left_cancel₀ (ne_of_gt hk0)
      linear_combination key
    have hb2 := bound_of_mul (A := -2) (B := (k : ℤ)) hQ e (by linarith) (by nlinarith)
    constructor <;> linarith [hb2.1, hb2.2]
  · -- $\varepsilon = 0$
    have hc : ell k (T y) - l = ell k y - l := by unfold dlt at h1; omega
    rw [h1, pow_one] at key ⊢
    rw [show Seta k 1 = (Finset.Icc (-1 : ℤ) 2).image (fun j => (k : ℤ) * j) by simp [Seta],
      Finset.mem_image]
    simp only [Finset.mem_Icc]
    rw [hc] at hLoZ'
    set η : ℤ := 2 * ((HiT k l (T y) : ℕ) : ℤ) - (aT y : ℤ) * ((HiT k l y : ℕ) : ℤ) with hη
    have e : (k : ℤ) ^ (ell k y - l) * η =
        (aT y : ℤ) * (LoT k l y : ℤ) + ((y % 2 : ℕ) : ℤ) - 2 * (LoT k l (T y) : ℤ) := by
      apply mul_left_cancel₀ (ne_of_gt hk0)
      rw [hη]; linear_combination key
    have hb2 := bound_of_mul (A := -2) (B := 3) hPZ e (by linarith) (by linarith)
    exact ⟨η, ⟨by linarith [hb2.1], by linarith [hb2.2]⟩, by rw [hη]; ring⟩
  · -- $\varepsilon = 1$
    have hc : ell k (T y) - l = (ell k y - l) + 1 := by unfold dlt at h2; omega
    rw [h2] at key ⊢
    rw [show Seta k 2 = (Finset.Icc (-2 * (k : ℤ) + 1) 2).image (fun j => (k : ℤ) * j) by simp [Seta],
      Finset.mem_image]
    simp only [Finset.mem_Icc]
    rw [hc, pow_succ] at hLoZ'
    set η : ℤ := 2 * (k : ℤ) * ((HiT k l (T y) : ℕ) : ℤ) - (aT y : ℤ) * ((HiT k l y : ℕ) : ℤ) with hη
    have e : (k : ℤ) ^ (ell k y - l) * η =
        (aT y : ℤ) * (LoT k l y : ℤ) + ((y % 2 : ℕ) : ℤ) - 2 * (LoT k l (T y) : ℤ) := by
      apply mul_left_cancel₀ (ne_of_gt hk0)
      rw [hη]; linear_combination key
    have hb2 := bound_of_mul (A := -2 * (k : ℤ)) (B := 3) hPZ e (by nlinarith) (by linarith)
    exact ⟨η, ⟨by linarith [hb2.1], by linarith [hb2.2]⟩, by rw [hη]; ring⟩

/-- The set of values has at most $2k + 2$ elements. -/
theorem Seta_card {k : ℕ} (hk : 2 ≤ k) (δ : ℕ) : (Seta k δ).card ≤ 2 * k + 2 := by
  unfold Seta
  split_ifs with h0 h1
  · rw [Int.card_Icc]; omega
  · refine le_trans Finset.card_image_le ?_
    rw [Int.card_Icc]; omega
  · refine le_trans Finset.card_image_le ?_
    rw [Int.card_Icc]; omega

theorem T_eq_of_two {y y' z' : ℕ} (h : 2 * z' = aT y * y' + y % 2) : T y' = z' := by
  rcases Nat.mod_two_eq_zero_or_one y with hb | hb
  · rw [aT, hb] at h; norm_num at h
    unfold T; rw [if_pos (by omega)]; omega
  · rw [aT, hb] at h; norm_num at h
    unfold T; rw [if_neg (by omega)]; omega

/-- The written proof's part (ii) of the top-splice lemma (module `U_TSPL`): if $\eta_t(\lambda_1) = \eta_t(\lambda_2)$, the cut from the top commutes with $T$. -/
theorem T_spT {k l1 l2 y : ℕ} (hk : 2 ≤ k) (hy : 0 < y) (hl2y : l2 ≤ ell k y)
    (hl2z : l2 ≤ ell k (T y)) (h : Veta k l1 y = Veta k l2 y) :
    T (spT k l1 l2 y) = spT k l1 l2 (T y) := by
  have key2 := Veta_key hk hy hl2y hl2z
  have hpow2 : (k : ℤ) ^ dlt k y * (k : ℤ) ^ (ell k y - l2) = (k : ℤ) ^ (ell k (T y) - l2) * (k : ℤ) := by
    rw [← pow_add, dlt_exp hk hy hl2y hl2z, pow_succ]
  have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have e2 : (2 : ℤ) * (spT k l1 l2 (T y) : ℤ) = (aT y : ℤ) * (spT k l1 l2 y : ℤ) + ((y % 2 : ℕ) : ℤ) := by
    apply mul_left_cancel₀ hk0
    unfold spT sp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    unfold Veta HiT at h
    unfold Veta HiT LoT at key2
    linear_combination (-2 * ((T y / k ^ (ell k (T y) - l1) : ℕ) : ℤ)) * hpow2 +
      (k : ℤ) ^ (ell k y - l2) * h + key2
  exact T_eq_of_two (by exact_mod_cast e2)

theorem iter_spT {k l1 l2 x r : ℕ} (hk : 2 ≤ k) (hx : 0 < x)
    (hl : ∀ t, t ≤ r → l2 ≤ ell k (T^[t] x))
    (h : ∀ t, t < r → Veta k l1 (T^[t] x) = Veta k l2 (T^[t] x)) :
    ∀ t, t ≤ r → T^[t] (spT k l1 l2 x) = spT k l1 l2 (T^[t] x) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    have hz := hl (t + 1) ht
    rw [Function.iterate_succ_apply'] at hz
    exact T_spT hk (iter_pos hx t) (hl t (by omega)) hz (h t (by omega))

end Collatz.Buchi.R3.F8a
