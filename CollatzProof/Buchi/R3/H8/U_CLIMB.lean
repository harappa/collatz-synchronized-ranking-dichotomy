import CollatzProof.Buchi.R3.H8.Defs
import CollatzProof.Buchi.R3.F56.UA
import CollatzProof.Buchi.R3.H6.U_MAIN

/-!
# `R3/H8`, implementation `U_CLIMB`: the climb and the landing

There is no upstream module.
Existing lemmas used: `H5.iter_add` (Terras with the exponent made explicit by `sig`, `R3/H5/U_U0.lean`),
`F56.lift_target` (extends a class modulo `2^M` to modulo `2^(M+c)`, `R3/F56/UA.lean`),
`H6.exists_mu0` (an odd number is invertible modulo `2^κ`, `R3/H6/U_MAIN.lean`),
`AutoWF.T_iter_mersenne_mul` (the `M` steps of `2^M Q - 1`, `AutoWFOdd.lean`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H8

open Collatz.Buchi

namespace UCLIMB

/-- If `k = 2^e k'`, then `k^a = 2^(e a) k'^a`. -/
lemma pow_split {k e k' : ℕ} (hkk : k = 2 ^ e * k') (a : ℕ) :
    k ^ a = 2 ^ (e * a) * k' ^ a := by
  rw [hkk, mul_pow, ← pow_mul]

/-- Changing the modulus: if `Y % 2^κ = ρ`, adding a multiple of `2^κ` does not change it. -/
lemma mod_add_mul (Y κ ρ Z : ℕ) (h : Y % 2 ^ κ = ρ) : (Y + 2 ^ κ * Z) % 2 ^ κ = ρ := by
  rw [Nat.add_mul_mod_self_left, h]

end UCLIMB

open UCLIMB in
/-- The climb: `k = 2^e k'` (`e ≥ 1`, `k'` odd). `X` and `a` are arbitrary, `c + 1 ≤ e m`, `M := e m - c`,
`t := e a + M`. Choosing the low `m` digits `p < k^m`, independently of the upper digits `W`, `T^t (X + k^a (p + k^m W)) = A + N W`,
its value is `d0` modulo `2^c`, and the slope satisfies `3^M k^m ≤ 2^M N` (in the written proof, `N = 2^c 3^(M + e₁) k'^(a+m)`). -/
theorem climb_affine {k e k' : ℕ} (he : 1 ≤ e) (hkk : k = 2 ^ e * k') (hk' : k' % 2 = 1)
    (X a m c d0 : ℕ) (hd0 : d0 < 2 ^ c) (hcm : c + 1 ≤ e * m) :
    ∃ p, p < k ^ m ∧ ∃ A Nn : ℕ, 3 ^ (e * m - c) * k ^ m ≤ 2 ^ (e * m - c) * Nn ∧
      ∀ W, T^[e * a + (e * m - c)] (X + k ^ a * (p + k ^ m * W)) = A + Nn * W ∧
        T^[e * a + (e * m - c)] (X + k ^ a * (p + k ^ m * W)) % 2 ^ c = d0 := by
  -- `1 ≤ e` follows from `c + 1 ≤ e m`, so it is not used.
  have _ := he
  set M := e * m - c with hMdef
  set E := e * a with hEdef
  have hκ : e * m = M + c := by omega
  have hM1 : 1 ≤ M := by omega
  have hka : k ^ a = 2 ^ E * k' ^ a := pow_split hkk a
  have hkm : k ^ m = 2 ^ M * 2 ^ c * k' ^ m := by
    rw [pow_split hkk m, hκ, pow_add]
  have hk'pos : 0 < k' := by omega
  set e₁ := H5.sig E X with he₁
  set B := T^[E] X with hB
  have hiter : ∀ z, T^[E] (X + 2 ^ E * z) = B + 3 ^ e₁ * z := fun z => H5.iter_add E X z
  -- The target class ρ' for the modulus
  obtain ⟨ρ', hρlt, hρM, hρT⟩ := F56.lift_target M c d0 (2 ^ M - 1)
  have h2M : 0 < 2 ^ M := by positivity
  have hρM' : ρ' % 2 ^ M = 2 ^ M - 1 := by
    rw [hρM, Nat.mod_eq_of_lt (by omega)]
  -- The low digits p
  set u := 3 ^ e₁ * k' ^ a with hu
  have hodd : u % 2 = 1 := by
    rw [hu, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod k']
    rw [hk']
    norm_num
  obtain ⟨p, hplt, hdvd⟩ := H6.exists_mu0 u (B + (2 ^ (M + c) - 1 - ρ')) (M + c) hodd
  set Y := B + u * p with hY
  have h2κ : 0 < 2 ^ (M + c) := by positivity
  have hYmod : Y % 2 ^ (M + c) = ρ' := by
    have heq : B + (2 ^ (M + c) - 1 - ρ') + u * p + 1 = (Y + 2 ^ (M + c)) - ρ' := by
      rw [hY]; omega
    rw [heq] at hdvd
    have h1 : ρ' ≡ Y + 2 ^ (M + c) [MOD 2 ^ (M + c)] :=
      (Nat.modEq_iff_dvd' (by omega)).mpr hdvd
    have h2 : Y + 2 ^ (M + c) ≡ Y [MOD 2 ^ (M + c)] := Nat.add_modEq_right
    have h3 := (h1.trans h2).symm
    unfold Nat.ModEq at h3
    rw [h3, Nat.mod_eq_of_lt hρlt]
  have hYM : Y % 2 ^ M = 2 ^ M - 1 := by
    rw [← Nat.mod_mod_of_dvd Y (pow_dvd_pow 2 (Nat.le_add_right M c)), hYmod, hρM']
  set q := Y / 2 ^ M + 1 with hq
  have hYq : Y + 1 = 2 ^ M * q := by
    have := Nat.div_add_mod Y (2 ^ M)
    rw [hq, mul_add, mul_one]; omega
  have hq1 : 1 ≤ q := Nat.le_add_left 1 _
  have hu1 : 1 ≤ u := by omega
  refine ⟨p, ?_, 3 ^ M * q - 1, 3 ^ M * 2 ^ c * u * k' ^ m, ?_, ?_⟩
  · calc p < 2 ^ (M + c) := hplt
      _ = 2 ^ (M + c) * 1 := (mul_one _).symm
      _ ≤ 2 ^ (M + c) * k' ^ m := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hk'pos)
      _ = k ^ m := by rw [hkm, pow_add]
  · have h : 2 ^ M * (3 ^ M * 2 ^ c * u * k' ^ m) = 3 ^ M * k ^ m * u := by
      rw [hkm]; ring
    rw [h]
    exact Nat.le_mul_of_pos_right _ hu1
  · intro W
    set R := 2 ^ c * u * k' ^ m * W with hR
    have hx : X + k ^ a * (p + k ^ m * W) = X + 2 ^ E * (k' ^ a * (p + k ^ m * W)) := by
      rw [hka, mul_assoc]
    have hE : T^[E] (X + k ^ a * (p + k ^ m * W)) = 2 ^ M * (q + R) - 1 := by
      rw [hx, hiter]
      have h : B + 3 ^ e₁ * (k' ^ a * (p + k ^ m * W)) = Y + 2 ^ M * R := by
        rw [hY, hR, hu, hkm]; ring
      rw [h, mul_add]
      omega
    have hTM : T^[M] (2 ^ M * (q + R) - 1) = 3 ^ M * (q + R) - 1 := by
      rw [AutoWF.T_iter_mersenne_mul M (q + R) (by omega) M le_rfl, Nat.sub_self, pow_zero,
        mul_one]
    have hsplit : T^[E + M] (X + k ^ a * (p + k ^ m * W)) = 3 ^ M * (q + R) - 1 := by
      rw [add_comm E M, Function.iterate_add_apply, hE, hTM]
    refine ⟨?_, ?_⟩
    · rw [hsplit]
      have h : 3 ^ M * R = 3 ^ M * 2 ^ c * u * k' ^ m * W := by rw [hR]; ring
      have h3q : 1 ≤ 3 ^ M * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [mul_add, h]
      omega
    · have hy : (Y + 2 ^ M * R) % 2 ^ (M + c) = ρ' := by
        have h : 2 ^ M * R = 2 ^ (M + c) * (u * k' ^ m * W) := by rw [hR, pow_add]; ring
        rw [h]
        exact mod_add_mul Y (M + c) ρ' _ hYmod
      have hval : T^[E + M] (X + k ^ a * (p + k ^ m * W)) = T^[M] (Y + 2 ^ M * R) := by
        rw [add_comm E M, Function.iterate_add_apply, hE]
        congr 1
        rw [mul_add]; omega
      rw [hval, hρT _ hy, Nat.mod_eq_of_lt hd0]

end Collatz.Buchi.R3.H8
