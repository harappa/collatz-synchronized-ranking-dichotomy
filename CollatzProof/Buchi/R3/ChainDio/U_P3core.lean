/-
Implementation of module `U_P3core` of the mirror lemmas (`ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`).
Written proof: step 3 of the proof of Lemma `ChainDio.chain3TP` (integer statements; no reals appear).

Difference from the written proof (`p3_exact`): in the case $\tau' = \tau$ the written proof uses LTE ($\nu_2(3^\varsigma - 1) \le 2 + \nu_2(\varsigma)$)
to get the first disjunct $2^{A_{\min}} \le 4\varsigma$; here, since $d := \tau' - 3^\varsigma\tau$
is nonzero also in the case $\tau' = \tau$ ($d = \tau(1 - 3^\varsigma)$, $\tau$ odd, $\varsigma \ge 1$), we show the second disjunct
$2^{A_{\min}} \le \lvert d\rvert \le \mu(1 + 3^\varsigma)$ in every case (LTE is not used).
-/
import CollatzProof.Buchi.R3.ChainDio.Statements
import CollatzProof.Buchi.R3.TransCh.U_Tools

set_option autoImplicit false

namespace Collatz.Buchi.R3.ChainDio.UP3core

/-- If $2^a u = 2^b v$ ($u, v$ odd), then $a = b$ and $u = v$. -/
theorem two_pow_mul_odd_inj {a b : ℕ} {u v : ℤ} (hu : Odd u) (hv : Odd v)
    (h : (2 : ℤ) ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  have key : ∀ {a b : ℕ} {u v : ℤ}, Odd u → (2 : ℤ) ^ a * u = 2 ^ b * v → a < b → False := by
    intro a b u v hu h hab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    have h2 : (2 : ℤ) ^ a * u = 2 ^ a * (2 * (2 ^ d * v)) := by rw [h]; ring
    have h3 : u = 2 * (2 ^ d * v) := mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) h2
    rw [h3] at hu
    exact (Int.not_even_iff_odd.mpr hu) (even_two_mul _)
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact (key hu h hab).elim
  · exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) h⟩
  · exact (key hv h.symm hab).elim

/-- An odd integer is nonzero. -/
theorem odd_ne_zero {z : ℤ} (hz : Odd z) : z ≠ 0 := by
  have := Int.odd_iff.mp hz
  omega

end Collatz.Buchi.R3.ChainDio.UP3core

namespace Collatz.Buchi.R3.ChainDio

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

/-- The first item of step 3 of the proof of Lemma `ChainDio.chain3TP` (exact match). -/
theorem p3_match {n s l l' : ℕ} {N N' e e' : ℤ} (hN : Odd N) (hN' : Odd N')
    (h : (3 : ℤ) ^ n = 2 ^ l * N + e) (h' : (3 : ℤ) ^ (n + s) = 2 ^ l' * N' + e')
    (hbd : |3 ^ s * e - e'| < 2 ^ min l l') : e' = 3 ^ s * e ∧ l' = l ∧ N' = 3 ^ s * N := by
  have hkey : 2 ^ l' * N' + e' = 3 ^ s * (2 ^ l * N + e) := by
    rw [← h', ← h, pow_add]; ring
  have hdvd : (2 : ℤ) ^ min l l' ∣ 3 ^ s * e - e' := by
    have hdiff : 3 ^ s * e - e' = 2 ^ l' * N' - 2 ^ l * (3 ^ s * N) := by
      linear_combination -hkey
    rw [hdiff]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow 2 (min_le_right _ _)) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (min_le_left _ _)) _)
  have h0 : 3 ^ s * e - e' = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hbd
  have he : e' = 3 ^ s * e := by linear_combination -h0
  have hprod : (2 : ℤ) ^ l' * N' = 2 ^ l * (3 ^ s * N) := by
    linear_combination hkey - he
  have hodd : Odd ((3 : ℤ) ^ s * N) := (Odd.pow (by decide : Odd (3 : ℤ))).mul hN
  obtain ⟨hl, hN''⟩ := UP3core.two_pow_mul_odd_inj hN' hodd hprod
  exact ⟨he, hl, hN''⟩

/-- The claim of step 3 of the proof of Lemma `ChainDio.chain3TP` (the integer form of $A_{\min} \le A'^*_\Delta$). -/
theorem p3_exact {α β σ τ σ' τ' : ℤ} {A A' s μ : ℕ}
    (hpair : (σ = α ∧ τ = β) ∨ (σ = β ∧ τ = α)) (hpair' : (σ' = α ∧ τ' = β) ∨ (σ' = β ∧ τ' = α))
    (hα : Odd α) (hβ : Odd β) (hμα : |α| ≤ μ) (hμβ : |β| ≤ μ) (hs : 1 ≤ s)
    (heq : σ' * 2 ^ A' + τ' = 3 ^ s * (σ * 2 ^ A + τ)) :
    2 ^ min A A' ≤ 4 * s ∨ (2 : ℤ) ^ min A A' ≤ μ * (1 + 3 ^ s) := by
  right
  have hτ : |τ| ≤ μ := by rcases hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
  have hτ' : |τ'| ≤ μ := by rcases hpair' with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
  have hτodd : Odd τ := by rcases hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
  have hτ0 : τ ≠ 0 := UP3core.odd_ne_zero hτodd
  have h3s : (1 : ℤ) < 3 ^ s := one_lt_pow₀ (by norm_num) (by omega)
  -- $2^{A_{\min}}$ divides $d := \tau' - 3^s\tau$ (look at the relation modulo $2^{A_{\min}}$).
  have hdvd : (2 : ℤ) ^ min A A' ∣ τ' - 3 ^ s * τ := by
    have hdiff : τ' - 3 ^ s * τ = 3 ^ s * σ * 2 ^ A - σ' * 2 ^ A' := by
      linear_combination heq
    rw [hdiff]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow 2 (min_le_left _ _)) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 (min_le_right _ _)) _)
  -- $d \ne 0$.
  have hd0 : τ' - 3 ^ s * τ ≠ 0 := by
    intro h0
    have hτ'eq : τ' = 3 ^ s * τ := by linear_combination h0
    by_cases hττ : τ' = τ
    · -- $\tau = 3^s\tau$ contradicts $\tau \ne 0$, $3^s > 1$.
      have : τ * (3 ^ s - 1) = 0 := by linear_combination -(hττ.symm.trans hτ'eq)
      rcases mul_eq_zero.mp this with h | h
      · exact hτ0 h
      · linarith
    · -- The pairs are swapped: $\sigma = \tau'$, $\sigma' = \tau$.
      have hsw : σ = τ' ∧ σ' = τ := by
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpair' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
      obtain ⟨hσ, hσ'⟩ := hsw
      rw [hσ, hσ', hτ'eq] at heq
      have h9 : (9 : ℤ) ^ s = 3 ^ s * 3 ^ s := by rw [← mul_pow]; norm_num
      have hcan : τ * (2 ^ A' * 1) = τ * (2 ^ A * 9 ^ s) := by
        linear_combination heq - τ * 2 ^ A * h9
      have h2 : (2 : ℤ) ^ A' * 1 = 2 ^ A * 9 ^ s := mul_left_cancel₀ hτ0 hcan
      have h9odd : Odd ((9 : ℤ) ^ s) := Odd.pow (by decide)
      obtain ⟨_, h1⟩ := UP3core.two_pow_mul_odd_inj odd_one h9odd h2
      have : (1 : ℤ) < 9 ^ s := one_lt_pow₀ (by norm_num) (by omega)
      omega
  have hle : (2 : ℤ) ^ min A A' ≤ |τ' - 3 ^ s * τ| :=
    Int.le_of_dvd (abs_pos.mpr hd0) ((dvd_abs _ _).mpr hdvd)
  have h3s0 : (0 : ℤ) ≤ 3 ^ s := by positivity
  calc (2 : ℤ) ^ min A A' ≤ |τ' - 3 ^ s * τ| := hle
    _ ≤ |τ'| + |3 ^ s * τ| := abs_sub _ _
    _ = |τ'| + 3 ^ s * |τ| := by rw [abs_mul, abs_of_nonneg h3s0]
    _ ≤ μ + 3 ^ s * μ := by gcongr
    _ = μ * (1 + 3 ^ s) := by ring

end Collatz.Buchi.R3.ChainDio
