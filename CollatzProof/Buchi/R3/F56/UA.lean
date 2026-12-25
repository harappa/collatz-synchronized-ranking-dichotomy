import CollatzProof.Buchi.R3.F56.Statements

/-!
# `lift_target` and `lemmaR`

Proves `lift_target` and `lemmaR`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F56

open Collatz.Buchi

/-- **`lift_target`**: extend the class `ρ` modulo `2^M` by `c` bits so that the class modulo `2^c` of the point at time `M` is `d0`.
(`T_iter_add`: `T^M(n + 2^M m) = T^M n + 3^e m`, and `3^e` is invertible modulo `2^c`.) -/
theorem lift_target (M c d0 ρ : ℕ) :
    ∃ ρ', ρ' < 2 ^ (M + c) ∧ ρ' % 2 ^ M = ρ % 2 ^ M ∧
      ∀ y, y % 2 ^ (M + c) = ρ' → T^[M] y % 2 ^ c = d0 % 2 ^ c := by
  set s := ρ % 2 ^ M with hsdef
  have hs : s < 2 ^ M := Nat.mod_lt _ (by positivity)
  obtain ⟨e, he⟩ := AutoWF.T_iter_add M s
  obtain ⟨E, hE⟩ := TopShort.lift (k := 2) (u := 3 ^ e) (m := 0) (Λ := c) (t1 := T^[M] s)
    (τ := d0) le_rfl (Nat.Coprime.pow_left e (by decide)) (Nat.zero_le _)
    (by rw [pow_zero]; exact Nat.modEq_one)
  rw [pow_zero, mul_one] at hE
  have hMsplit : 2 ^ (M + c) = 2 ^ M * 2 ^ c := pow_add 2 M c
  have hdvd : 2 ^ M ∣ 2 ^ (M + c) := pow_dvd_pow 2 (by omega)
  refine ⟨(s + 2 ^ M * E) % 2 ^ (M + c), Nat.mod_lt _ (by positivity), ?_, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  intro y hy
  have hyM : y % 2 ^ M = s := by
    rw [← Nat.mod_mod_of_dvd y hdvd, hy, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hs]
  have hyq : y / 2 ^ M ≡ E [MOD 2 ^ c] := by
    unfold Nat.ModEq
    rw [← Nat.mod_mul_right_div_self, ← hMsplit, hy, hMsplit, Nat.mod_mul_right_div_self,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hs, zero_add]
  have hydec : y = s + 2 ^ M * (y / 2 ^ M) := by rw [← hyM]; exact (Nat.mod_add_div y _).symm
  have hTM : T^[M] y = T^[M] s + 3 ^ e * (y / 2 ^ M) := by
    rw [hydec, he]; congr 2; rw [← hydec]
  rw [hTM]
  exact (Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ hyq)).trans hE

/-- **`lemmaR`**: the class `r_κ` of the word `β(d0) 1^κ β(d0)`. From `ascent_class` (`TopShort`) and `lift_target`.
The conclusion includes "if `κ ≥ 2` then `r_κ ≥ 3`" (the parity word of the first `2c + κ` steps of `r_κ`
contains `11`, while the parity sequences `0^∞`, `(10)^∞`, `(01)^∞` of the orbits of `0, 1, 2` do not contain `11`). -/
theorem lemmaR (c d0 κ : ℕ) (hd0 : d0 < 2 ^ c) :
    ∃ r, r < 2 ^ (2 * c + κ) ∧ (2 ≤ κ → 3 ≤ r) ∧ ∀ P, P % 2 ^ (2 * c + κ) = r →
      P % 2 ^ c = d0 ∧ T^[c + κ] P % 2 ^ c = d0 ∧ 3 ^ κ * P ≤ 2 ^ (c + κ) * T^[c + κ] P := by
  -- Step 1: the class `ρ1` modulo `2^{c+κ}` (`P ≡ d0 (mod 2^c)`, `T^c P ≡ -1 (mod 2^κ)`)
  obtain ⟨ρ1, hρ1lt, hρ1c, hρ1⟩ := lift_target c κ (2 ^ κ - 1) d0
  -- Step 2: the class `ρ2` modulo `2^{c+κ+c}` (`T^{c+κ} P ≡ d0 (mod 2^c)`)
  obtain ⟨ρ2, hρ2lt, hρ2c, hρ2⟩ := lift_target (c + κ) c d0 ρ1
  have hexp : 2 * c + κ = c + κ + c := by ring
  have hd0' : d0 % 2 ^ c = d0 := Nat.mod_eq_of_lt hd0
  have hκ1 : (2 ^ κ - 1) % 2 ^ κ = 2 ^ κ - 1 :=
    Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := κ); omega)
  have hdvd : 2 ^ (c + κ) ∣ 2 ^ (c + κ + c) := pow_dvd_pow 2 (by omega)
  have hdvd' : 2 ^ c ∣ 2 ^ (c + κ) := pow_dvd_pow 2 (by omega)
  -- Properties of the points of the class `ρ2`
  have key : ∀ P, P % 2 ^ (2 * c + κ) = ρ2 →
      P % 2 ^ c = d0 ∧ T^[c] P % 2 ^ κ = 2 ^ κ - 1 ∧ T^[c + κ] P % 2 ^ c = d0 := by
    intro P hP
    rw [hexp] at hP
    have hP1 : P % 2 ^ (c + κ) = ρ1 := by
      rw [← Nat.mod_mod_of_dvd P hdvd, hP, hρ2c, Nat.mod_eq_of_lt hρ1lt]
    refine ⟨?_, ?_, ?_⟩
    · rw [← Nat.mod_mod_of_dvd P hdvd', hP1]
      exact hρ1c.trans hd0'
    · rw [hρ1 P hP1, hκ1]
    · rw [hρ2 P hP, hd0']
  refine ⟨ρ2, by rw [hexp]; exact hρ2lt, ?_, ?_⟩
  · intro hκ2
    by_contra hlt
    push Not at hlt
    have hP : ρ2 % 2 ^ (2 * c + κ) = ρ2 := Nat.mod_eq_of_lt (by rw [hexp]; exact hρ2lt)
    obtain ⟨-, h2, -⟩ := key ρ2 hP
    have hsmall : T^[c] ρ2 ≤ 2 := AutoWF2e.iter_small ρ2 (by omega) c
    have h4 : 4 ≤ 2 ^ κ := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ2
    rw [Nat.mod_eq_of_lt (by omega)] at h2
    omega
  · intro P hP
    obtain ⟨h1, h2, h3⟩ := key P hP
    refine ⟨h1, h3, ?_⟩
    -- `T^c P = 2^κ λ - 1`, `T^κ (T^c P) = 3^κ λ - 1`
    set X := T^[c] P with hX
    have hpos : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
    have hXdec : X = 2 ^ κ * (X / 2 ^ κ + 1) - 1 := by
      have := Nat.mod_add_div X (2 ^ κ)
      rw [h2] at this
      rw [Nat.mul_add, mul_one]
      omega
    have hlam : 1 ≤ X / 2 ^ κ + 1 := Nat.le_add_left 1 _
    set lam := X / 2 ^ κ + 1 with hlamdef
    have hTX : T^[κ] X = 3 ^ κ * lam - 1 := by
      rw [hXdec, AutoWF.T_iter_mersenne_mul κ lam hlam κ le_rfl]; simp
    have hTP : T^[c + κ] P = T^[κ] X := by
      rw [hX, ← Function.iterate_add_apply, add_comm]
    rw [hTP, hTX]
    have hPle : P ≤ 2 ^ c * X := AutoWF.le_two_pow_T_iter c P
    have h23 : 2 ^ κ ≤ 3 ^ κ := Nat.pow_le_pow_left (by norm_num) κ
    have h3pos : 1 ≤ 3 ^ κ * lam := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2pos : 1 ≤ 2 ^ κ * lam := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hX' : X = 2 ^ κ * lam - 1 := hXdec
    -- `3^κ (2^κ λ - 1) ≤ 2^κ (3^κ λ - 1)`
    have hcore : 3 ^ κ * X ≤ 2 ^ κ * (3 ^ κ * lam - 1) := by
      rw [hX', Nat.mul_sub, Nat.mul_sub, mul_one, mul_one]
      have e : 3 ^ κ * (2 ^ κ * lam) = 2 ^ κ * (3 ^ κ * lam) := by ring
      rw [e]
      omega
    calc 3 ^ κ * P ≤ 3 ^ κ * (2 ^ c * X) := Nat.mul_le_mul_left _ hPle
      _ = 2 ^ c * (3 ^ κ * X) := by ring
      _ ≤ 2 ^ c * (2 ^ κ * (3 ^ κ * lam - 1)) := Nat.mul_le_mul_left _ hcore
      _ = 2 ^ (c + κ) * (3 ^ κ * lam - 1) := by rw [pow_add]; ring

end Collatz.Buchi.R3.F56
