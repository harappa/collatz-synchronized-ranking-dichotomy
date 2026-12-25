/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_T5`.
Written proof: the lemma of this module
(the 2-adic expansion of a rational with odd denominator is eventually periodic).
The upstream module `U_CONG` is used, and the auxiliary lemmas of `U_CONG` (`two_pow_ne`, `oddDen_mul`, `oddDen_natCast`) are
copied into the namespace `UT5` of this file.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_CONG

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UT5

/-! ### Copies of the auxiliary lemmas `UCONG` of the module `U_CONG` -/

theorem oddDen_mul {a b : ℚ} (ha : Odd a.den) (hb : Odd b.den) : Odd (a * b).den :=
  Odd.of_dvd_nat (ha.mul hb) (Rat.mul_den_dvd a b)

theorem oddDen_natCast (n : ℕ) : Odd (n : ℚ).den := by
  simp

theorem two_pow_ne (n : ℕ) : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero

/-! ### Residues -/

theorem oddDen_div_int (n k : ℤ) (hk : Odd k) : Odd ((n : ℚ) / k).den := by
  have h := Rat.den_dvd n k
  rw [Rat.divInt_eq_div] at h
  rcases Nat.even_or_odd ((n : ℚ) / k).den with he | ho
  · exfalso
    obtain ⟨r, hr⟩ := he
    have : (2 : ℤ) ∣ k := dvd_trans ⟨(r : ℤ), by rw [hr]; push_cast; ring⟩ h
    exact (Int.not_even_iff_odd.2 hk) (even_iff_two_dvd.2 this)
  · exact ho

/-- $D r \equiv N \pmod{2^a}$ ($r$ = `res2 a ξ`). -/
theorem den_mul_res2 (a : ℕ) {ξ : ℚ} (hξ : Odd ξ.den) :
    (ξ.den : ℤ) * (res2 a ξ : ℤ) ≡ ξ.num [ZMOD ((2 ^ a : ℕ) : ℤ)] := by
  have : NeZero (2 ^ a) := ⟨by positivity⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  have hcop : Nat.Coprime ξ.den (2 ^ a) := Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hξ)
  push_cast
  unfold res2
  rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm (ξ.den : ZMod (2 ^ a)), mul_assoc,
    ZMod.coe_mul_inv_eq_one _ hcop, mul_one]

end UT5

open UT5

/-- The range of the residue. -/
theorem res2_lt (a : ℕ) (ξ : ℚ) : res2 a ξ < 2 ^ a := by
  have : NeZero (2 ^ a) := ⟨by positivity⟩
  exact ZMod.val_lt _

/-- The residue is congruent. -/
theorem cong2_res2 (a : ℕ) {ξ : ℚ} (hξ : Odd ξ.den) : Cong2 a ξ (res2 a ξ : ℚ) := by
  obtain ⟨k, hk⟩ := (Int.ModEq.dvd (den_mul_res2 a hξ))
  unfold Cong2
  have hD : (ξ.den : ℚ) ≠ 0 := by exact_mod_cast ξ.den_nz
  have : (ξ - (res2 a ξ : ℚ)) / 2 ^ a = (k : ℚ) / ((ξ.den : ℤ) : ℚ) := by
    have hk' : ((ξ.num - (ξ.den : ℤ) * (res2 a ξ : ℤ) : ℤ) : ℚ) = (((2 ^ a : ℕ) : ℤ) * k : ℤ) := by rw [hk]
    push_cast at hk'
    have hξd : ξ * (ξ.den : ℚ) = ξ.num := Rat.mul_den_eq_num ξ
    rw [div_eq_div_iff (two_pow_ne a) (by exact_mod_cast ξ.den_nz)]
    push_cast
    linear_combination hξd + hk'
  rw [this]
  exact oddDen_div_int _ _ ((Int.odd_coe_nat _).2 hξ)

/-- Residues of natural numbers. -/
theorem res2_nat (a n : ℕ) : res2 a (n : ℚ) = n % 2 ^ a := by
  unfold res2
  simp [ZMod.val_natCast]

/-- The denominator of a shift is odd. -/
theorem oddDen_sh2 (a : ℕ) {ξ : ℚ} (hξ : Odd ξ.den) : Odd (sh2 a ξ).den := cong2_res2 a hξ

/-- Splitting the residue: the lowest $a + b$ digits = the lowest $a$ digits + $2^a\cdot$(the lowest $b$ digits of the shifted number). -/
theorem res2_add (a b : ℕ) {ξ : ℚ} (hξ : Odd ξ.den) :
    res2 (a + b) ξ = res2 a ξ + 2 ^ a * res2 b (sh2 a ξ) := by
  have h1 := cong2_res2 (a + b) hξ
  have hs := cong2_res2 b (oddDen_sh2 a hξ)
  have h2 : Cong2 (a + b) ξ ((res2 a ξ + 2 ^ a * res2 b (sh2 a ξ) : ℕ) : ℚ) := by
    unfold Cong2 at hs ⊢
    have : (ξ - ((res2 a ξ + 2 ^ a * res2 b (sh2 a ξ) : ℕ) : ℚ)) / 2 ^ (a + b) =
        (sh2 a ξ - (res2 b (sh2 a ξ) : ℚ)) / 2 ^ b := by
      unfold sh2
      push_cast
      field_simp
      ring
    rw [this]; exact hs
  have hlt1 := res2_lt a ξ
  have hlt2 := res2_lt b (sh2 a ξ)
  have hlt : res2 a ξ + 2 ^ a * res2 b (sh2 a ξ) < 2 ^ (a + b) := by
    rw [pow_add]
    have : 2 ^ a * (res2 b (sh2 a ξ) + 1) ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_left _ hlt2
    nlinarith
  exact cong2_residue_unique (res2_lt _ _) hlt h1 h2

/-- Composition of shifts. -/
theorem sh2_add (a b : ℕ) {ξ : ℚ} (hξ : Odd ξ.den) : sh2 (a + b) ξ = sh2 b (sh2 a ξ) := by
  have h := res2_add a b hξ
  unfold sh2 at *
  rw [h]
  push_cast
  field_simp
  ring

/-- The lemma of module `U_T5`: the 2-adic expansion of a rational with odd denominator is eventually periodic. -/
theorem exists_period {ξ : ℚ} (hξ : Odd ξ.den) :
    ∃ π₀ π : ℕ, 1 ≤ π ∧ ∀ a, π₀ ≤ a → sh2 (a + π) ξ = sh2 a ξ := by
  set D := ξ.den with hDdef
  set K : ℤ := (ξ.num.natAbs : ℤ) + D
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast ξ.den_nz
  have hz : ∀ a, ∃ z : ℤ, sh2 a ξ * D = z ∧ z ∈ Finset.Icc (-K) K := by
    intro a
    have hx : Odd (sh2 a ξ * D).den := oddDen_mul (oddDen_sh2 a hξ) (oddDen_natCast _)
    have hval : sh2 a ξ * D = ((ξ.num - (D : ℤ) * (res2 a ξ : ℤ) : ℤ) : ℚ) / ((2 ^ a : ℤ) : ℚ) := by
      unfold sh2
      have hξd : ξ * (ξ.den : ℚ) = ξ.num := Rat.mul_den_eq_num ξ
      field_simp
      push_cast
      linear_combination (2 : ℚ) ^ a * hξd
    have hdvd := Rat.den_dvd (ξ.num - (D : ℤ) * (res2 a ξ : ℤ)) (2 ^ a)
    rw [Rat.divInt_eq_div, ← hval] at hdvd
    have hcop : Nat.Coprime (sh2 a ξ * D).den (2 ^ a) := Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hx)
    have hdvd' : (sh2 a ξ * D).den ∣ 2 ^ a := by exact_mod_cast hdvd
    have h1 : (sh2 a ξ * D).den = 1 := Nat.Coprime.eq_one_of_dvd hcop hdvd'
    refine ⟨(sh2 a ξ * D).num, (Rat.coe_int_num_of_den_eq_one h1).symm, ?_⟩
    have hz2 : ((sh2 a ξ * D).num : ℚ) * 2 ^ a = ((ξ.num - (D : ℤ) * (res2 a ξ : ℤ) : ℤ) : ℚ) := by
      rw [Rat.coe_int_num_of_den_eq_one h1, hval]; push_cast; field_simp
    have hz3 : (sh2 a ξ * D).num * 2 ^ a = ξ.num - (D : ℤ) * (res2 a ξ : ℤ) := by exact_mod_cast hz2
    have hr := res2_lt a ξ
    have hr' : (res2 a ξ : ℤ) < 2 ^ a := by exact_mod_cast hr
    have hpos : (1 : ℤ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have hn1 : -(ξ.num.natAbs : ℤ) ≤ ξ.num := by rw [← Int.abs_eq_natAbs]; exact neg_abs_le _
    have hn2 : ξ.num ≤ (ξ.num.natAbs : ℤ) := by rw [← Int.abs_eq_natAbs]; exact le_abs_self _
    have hr0 : (0 : ℤ) ≤ res2 a ξ := by positivity
    have hD0 : (0 : ℤ) ≤ D := by positivity
    rw [Finset.mem_Icc]
    constructor <;> nlinarith
  choose z hz using hz
  obtain ⟨a, a', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun a => (⟨z a, (hz a).2⟩ : Finset.Icc (-K) K))
  have hzz : z a = z a' := by simpa using heq
  have hsh : sh2 a ξ = sh2 a' ξ := by
    have h1 := (hz a).1
    have h2 := (hz a').1
    rw [hzz] at h1
    exact mul_right_cancel₀ hD (h1.trans h2.symm)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨a, a' - a, by omega, fun c hc => ?_⟩
    rw [show c + (a' - a) = a' + (c - a) by omega, sh2_add a' (c - a) hξ, ← hsh, ← sh2_add a (c - a) hξ,
      show a + (c - a) = c by omega]
  · refine ⟨a', a - a', by omega, fun c hc => ?_⟩
    rw [show c + (a - a') = a + (c - a') by omega, sh2_add a (c - a') hξ, hsh, ← sh2_add a' (c - a') hξ,
      show a' + (c - a') = c by omega]

end Collatz.Buchi.R3.LevL
