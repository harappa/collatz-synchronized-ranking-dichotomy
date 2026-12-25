import CollatzProof.Buchi.R3.PsiEx.Statements

/-!
# Arithmetic of $P(n)$

* `psiP_decomp`: $n + 1 = (P(n) + 1)\,3^t$, $P(n) \not\equiv 2 \pmod 3$ ($P(n) + 1$ is not divisible by 3).
* `psiP_spec`: if $m \not\equiv 2 \pmod 3$, then $P((m+1)3^t - 1) = m$ (uniqueness).
* `psiP_eq_arith`: the arithmetic form $P(n) = (n+1)/3^{v_3(n+1)} - 1$.
* `psi_eprec_iff`: for $n > 2$, $P(T(n)) \not< P(n) \iff n \equiv 2 \pmod 6$ (item (c) of the written proof).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.PsiEx

open Collatz.Buchi

/-- The predicate that skips the digit 2. -/
abbrev is2 : ℕ → Bool := fun d => decide (d = 2)

lemma ofDigits_dropWhile_decomp (L : List ℕ) :
    ∃ t, Nat.ofDigits 3 L + 1 = (Nat.ofDigits 3 (L.dropWhile is2) + 1) * 3 ^ t := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons d L ih =>
    obtain ⟨t, ht⟩ := ih
    by_cases hd : d = 2
    · subst hd
      refine ⟨t + 1, ?_⟩
      rw [List.dropWhile_cons, ite_eq_left_of_eq_true _ _ (by simp), Nat.ofDigits_cons, pow_succ]
      calc 2 + 3 * Nat.ofDigits 3 L + 1 = 3 * (Nat.ofDigits 3 L + 1) := by ring
        _ = _ := by rw [ht]; ring
    · refine ⟨0, ?_⟩
      rw [List.dropWhile_cons, ite_eq_right_of_eq_false _ _ (by simpa using hd)]
      simp

lemma ofDigits_dropWhile_mod (L : List ℕ) (hL : ∀ d ∈ L, d < 3) :
    Nat.ofDigits 3 (L.dropWhile is2) % 3 ≠ 2 := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have hd3 : d < 3 := hL d List.mem_cons_self
    by_cases hd : d = 2
    · rw [List.dropWhile_cons, ite_eq_left_of_eq_true _ _ (by simp [hd])]
      exact ih (fun e he => hL e (List.mem_cons_of_mem _ he))
    · rw [List.dropWhile_cons, ite_eq_right_of_eq_false _ _ (by simpa using hd), Nat.ofDigits_cons]
      omega

/-- $n + 1 = (P(n) + 1)3^t$, $P(n) \not\equiv 2 \pmod 3$. -/
lemma psiP_decomp (n : ℕ) : ∃ t, n + 1 = (psiP n + 1) * 3 ^ t ∧ psiP n % 3 ≠ 2 := by
  obtain ⟨t, ht⟩ := ofDigits_dropWhile_decomp (Nat.digits 3 n)
  rw [Nat.ofDigits_digits] at ht
  exact ⟨t, ht, ofDigits_dropWhile_mod _ (fun d hd => Nat.digits_lt_base (by norm_num) hd)⟩

lemma psiP_le (n : ℕ) : psiP n ≤ n := by
  obtain ⟨t, ht, -⟩ := psiP_decomp n
  have : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by norm_num)
  have : (psiP n + 1) * 1 ≤ (psiP n + 1) * 3 ^ t := Nat.mul_le_mul_left _ this
  omega

lemma ofDigits_rep2 (t : ℕ) : Nat.ofDigits 3 (List.replicate t 2) + 1 = 3 ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]; omega

/-- The base-3 digit sequence of $(m+1)3^t - 1$ (from the least significant digit) is $t$ digits 2 followed by the digit sequence of $m$. -/
lemma digits_rep2_append (m t : ℕ) :
    Nat.digits 3 ((m + 1) * 3 ^ t - 1) = List.replicate t 2 ++ Nat.digits 3 m := by
  have hval : (m + 1) * 3 ^ t - 1 = Nat.ofDigits 3 (List.replicate t 2 ++ Nat.digits 3 m) := by
    rw [Nat.ofDigits_append, Nat.ofDigits_digits, List.length_replicate]
    have := ofDigits_rep2 t
    have hp : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by norm_num)
    have e : (m + 1) * 3 ^ t = m * 3 ^ t + 3 ^ t := by ring
    rw [e, mul_comm m]
    omega
  rw [hval]
  apply Nat.digits_ofDigits 3 (by norm_num)
  · intro l hl
    rcases List.mem_append.mp hl with h | h
    · rw [List.eq_of_mem_replicate h]; norm_num
    · exact Nat.digits_lt_base (by norm_num) h
  · intro h
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.digits_zero, List.append_nil] at h ⊢
      rw [List.getLast_replicate]; norm_num
    · rw [List.getLast_append_of_ne_nil _ (Nat.digits_ne_nil_iff_ne_zero.mpr hm0)]
      exact Nat.getLast_digit_ne_zero 3 hm0

/-- If $m \not\equiv 2 \pmod 3$, dropping the leading run of 2s leaves only the digit sequence of $m$. -/
lemma dropWhile_rep2_append (m t : ℕ) (hm : m % 3 ≠ 2) :
    (List.replicate t 2 ++ Nat.digits 3 m).dropWhile is2 = Nat.digits 3 m := by
  rw [List.dropWhile_append_of_pos (by intro a ha; simp [List.eq_of_mem_replicate ha])]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm0), List.dropWhile_cons,
      ite_eq_right_of_eq_false _ _ (by simpa using hm)]

/-- If $m \not\equiv 2 \pmod 3$, then $P((m+1)3^t - 1) = m$. -/
lemma psiP_spec (m t : ℕ) (hm : m % 3 ≠ 2) : psiP ((m + 1) * 3 ^ t - 1) = m := by
  unfold psiP
  rw [digits_rep2_append, dropWhile_rep2_append m t hm, Nat.ofDigits_digits]

/-- A restatement of uniqueness: if $n + 1 = (m+1)3^t$ and $m \not\equiv 2 \pmod 3$, then $P(n) = m$. -/
lemma psiP_of_eq {n m t : ℕ} (h : n + 1 = (m + 1) * 3 ^ t) (hm : m % 3 ≠ 2) : psiP n = m := by
  have : n = (m + 1) * 3 ^ t - 1 := by omega
  rw [this]; exact psiP_spec m t hm

/-- The arithmetic form: $P(n) = (n+1)/3^{v_3(n+1)} - 1$ ($P(n) + 1 = \Psi(n)$ is the part of $n+1$ coprime to 3). -/
lemma psiP_eq_arith (n : ℕ) : psiP n = (n + 1) / 3 ^ padicValNat 3 (n + 1) - 1 := by
  obtain ⟨t, ht, hm⟩ := psiP_decomp n
  have h3 : ¬ 3 ∣ psiP n + 1 := by omega
  have hv : padicValNat 3 (n + 1) = t := by
    rw [ht, padicValNat.mul (by omega) (by positivity), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd h3, zero_add]
  rw [hv, ht, Nat.mul_div_cancel _ (by positivity)]
  omega

/-- The arithmetic of item (c) of the written proof: for $n > 2$, $P(T(n)) \not< P(n) \iff n \equiv 2 \pmod 6$. -/
lemma psi_eprec_iff (n : ℕ) (hn : 2 < n) : ¬ psiP (T n) < psiP n ↔ n % 6 = 2 := by
  obtain ⟨t, ht, hm⟩ := psiP_decomp n
  by_cases hpar : n % 2 = 0
  · have hT : T n = n / 2 := by simp [T, hpar]
    by_cases h3 : n % 3 = 2
    · -- Failure: $P(T n) = n/2$, $P(n) \le (n+1)/3 - 1$
      have h6 : n % 6 = 2 := by omega
      simp only [h6, iff_true, not_lt]
      have hTn : psiP (T n) = n / 2 := by
        rw [hT]; exact psiP_of_eq (t := 0) (by simp) (by omega)
      have ht1 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · subst h0; simp at ht; omega
        · exact h0
      have h33 : 3 ≤ 3 ^ t := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
      have : (psiP n + 1) * 3 ≤ (psiP n + 1) * 3 ^ t := Nat.mul_le_mul_left _ h33
      rw [hTn]; omega
    · -- Descent: $P(n) = n$, $P(T n) \le n/2 < n$
      have h6 : n % 6 ≠ 2 := by omega
      simp only [h6, iff_false, not_not]
      have hPn : psiP n = n := psiP_of_eq (t := 0) (by simp) h3
      rw [hPn, hT]
      have := psiP_le (n / 2)
      omega
  · -- Odd: $\Psi$ is halved
    have h6 : n % 6 ≠ 2 := by omega
    simp only [h6, iff_false, not_not]
    have hT : T n = (3 * n + 1) / 2 := by simp [T, hpar]
    have hodd : Odd (3 ^ t) := Odd.pow (by decide)
    have hev : Even (psiP n + 1) := by
      have : Even ((psiP n + 1) * 3 ^ t) := by
        rw [← ht]; exact Nat.even_iff.mpr (by omega)
      rcases Nat.even_mul.mp this with h | h
      · exact h
      · exact absurd h (Nat.not_even_iff_odd.mpr hodd)
    obtain ⟨h, hh⟩ := hev
    have hh1 : 1 ≤ h := by omega
    have hTn : psiP (T n) = h - 1 := by
      apply psiP_of_eq (t := t + 1)
      · rw [hT, pow_succ]
        have e : n + 1 = 2 * (h * 3 ^ t) := by rw [ht, hh]; ring
        have e2 : (h - 1 + 1) * (3 ^ t * 3) = 3 * (h * 3 ^ t) := by
          rw [Nat.sub_add_cancel hh1]; ring
        rw [e2]; omega
      · omega
    rw [hTn]; omega

end Collatz.Buchi.R3.PsiEx
