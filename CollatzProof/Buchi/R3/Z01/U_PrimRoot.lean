/-
Implementation of the module `U_PrimRoot` (no provisional proofs (markers of gaps in the proofs)).

* `orderOf_two_three_pow`: for $m \ge 1$, $\mathrm{ord}_{3^m} 2 = 2\cdot 3^{m-1}$ (2 is a primitive root modulo $3^m$).
  The route: LTE (`padicValNat.pow_sub_pow`) gives $v_3(4^s - 1) = 1 + v_3(s)$, and from it
  $3^m \mid 2^s - 1 \iff 2\cdot3^{m-1} \mid s$. The argument is written here so that it goes through
  within the imports of this file (auxiliary lemmas in the namespace `…Z01.UPrimRoot`).
* `two_pow_cover`: the middle part of the corresponding lemma of the written proof. The existing `R3.F12.exp_crt` ($m_0 = 0$, $c_3 = x$, `lam' = b0`) gives
  congruences modulo $3^{\mu'}$ and modulo $b_0$, which are combined by the Chinese remainder theorem (`Nat.modEq_and_modEq_iff_modEq_mul`).

This module does not use the definitions of `Defs` (the import line is kept; the import of
`Defs` could be removed).
-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.F12.F0C

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UPrimRoot

theorem not_three_dvd_of_three_dvd_sub_one {g : ℕ} (hg : 1 ≤ g) (h : 3 ∣ g - 1) : ¬ 3 ∣ g := by
  omega

/-- Lifting the exponent (LTE): if `3 ∣ g - 1`, then `v_3(g^s - 1) = v_3(g - 1) + v_3(s)` (`s ≠ 0`). -/
theorem v3_pow_sub_one {g : ℕ} (hg : 1 < g) (h3 : 3 ∣ g - 1) {s : ℕ} (hs : s ≠ 0) :
    padicValNat 3 (g ^ s - 1) = padicValNat 3 (g - 1) + padicValNat 3 s := by
  have := padicValNat.pow_sub_pow (p := 3) (x := g) (y := 1) (by decide) hg (by simpa using h3)
    (not_three_dvd_of_three_dvd_sub_one hg.le h3) hs
  simpa using this

/-- `v_3(4^o - 1) = 1 + v_3(o)` (`o ≠ 0`). -/
theorem v3_four_pow_sub_one {o : ℕ} (ho : o ≠ 0) :
    padicValNat 3 (4 ^ o - 1) = 1 + padicValNat 3 o := by
  rw [v3_pow_sub_one (by norm_num) (by norm_num) ho]
  norm_num

theorem two_pow_mod_three (s : ℕ) : 2 ^ s % 3 = if s % 2 = 0 then 1 else 2 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with h1 h2 h2 <;> omega

/-- `3^t ∣ 2^s - 1 ⟺ 2·3^{t-1} ∣ s` (`t ≥ 1`). -/
theorem three_pow_dvd_two_pow_sub_one_iff (t s : ℕ) (ht : 1 ≤ t) :
    3 ^ t ∣ 2 ^ s - 1 ↔ 2 * 3 ^ (t - 1) ∣ s := by
  constructor
  · intro h
    have h3 : 3 ∣ 2 ^ s - 1 := (dvd_pow_self 3 (by omega)).trans h
    have hs2 : s % 2 = 0 := by
      have := two_pow_mod_three s
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      split_ifs at this with hh
      · exact hh
      · omega
    obtain ⟨s', rfl⟩ : ∃ s', s = 2 * s' := ⟨s / 2, by omega⟩
    rcases Nat.eq_zero_or_pos s' with h0 | hpos
    · subst h0; simp
    · rw [pow_mul] at h
      norm_num at h
      have hne : 4 ^ s' - 1 ≠ 0 := by
        have : 4 ≤ 4 ^ s' := Nat.le_self_pow (by omega) 4
        omega
      have hle := (padicValNat_dvd_iff_le hne).1 h
      rw [v3_four_pow_sub_one (by omega)] at hle
      have : 3 ^ (t - 1) ∣ s' := (padicValNat_dvd_iff_le (by omega)).2 (by omega)
      exact Nat.mul_dvd_mul_left 2 this
  · rintro ⟨q, rfl⟩
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · subst h0; simp
    · rw [mul_assoc, pow_mul]
      norm_num
      have hne : 4 ^ (3 ^ (t - 1) * q) - 1 ≠ 0 := by
        have : 4 ≤ 4 ^ (3 ^ (t - 1) * q) := Nat.le_self_pow (by positivity) 4
        omega
      refine (padicValNat_dvd_iff_le hne).2 ?_
      rw [v3_four_pow_sub_one (by positivity), padicValNat.mul (by positivity) (by omega),
        padicValNat.prime_pow]
      omega

end UPrimRoot

/-- 2 is a primitive root modulo $3^m$. -/
theorem orderOf_two_three_pow {m : ℕ} (hm : 1 ≤ m) :
    orderOf (2 : ZMod (3 ^ m)) = 2 * 3 ^ (m - 1) := by
  have key : ∀ s, (2 : ZMod (3 ^ m)) ^ s = 1 ↔ 2 * 3 ^ (m - 1) ∣ s := by
    intro s
    rw [← UPrimRoot.three_pow_dvd_two_pow_sub_one_iff m s hm]
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have : ((2 ^ s : ℕ) : ZMod (3 ^ m)) = ((1 : ℕ) : ZMod (3 ^ m)) ↔ 3 ^ m ∣ 2 ^ s - 1 := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm, Nat.modEq_iff_dvd' h1]
    simpa using this
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((key _).2 dvd_rfl)
  · exact (key _).1 (pow_orderOf_eq_one _)

/-- The middle part of the corresponding lemma of the written proof: $\langle 2\rangle \supseteq \{x \equiv 1 \bmod E\}$ (modulo $D = 3^{\mu'}b_0$). -/
theorem two_pow_cover {b0 μ' x : ℕ} (hb : b0 % 2 = 1) (h3 : ¬ 3 ∣ b0)
    (hμ : padicValNat 3 (orderOf (2 : ZMod b0)) + 1 ≤ μ')
    (hx : x ≡ 1 [MOD 3 ^ (padicValNat 3 (orderOf (2 : ZMod b0)) + 1) * b0]) :
    ∃ f, 2 ^ f ≡ x [MOD 3 ^ μ' * b0] := by
  have hcop6 : Nat.Coprime b0 6 := by
    have h2 : Nat.Coprime b0 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
    have h3' : Nat.Coprime b0 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; exact h3
    simpa using Nat.Coprime.mul_right h2 h3'
  have hx3 : x ≡ 2 ^ 0 [MOD 3 ^ (padicValNat 3 (orderOf (2 : ZMod b0)) + 1)] := by
    rw [pow_zero]; exact Nat.ModEq.of_mul_right b0 hx
  have hxb : x ≡ 1 [MOD b0] := Nat.ModEq.of_mul_left _ hx
  obtain ⟨f0, Ω, -, hf⟩ := R3.F12.exp_crt hcop6 μ' x 0 hμ hx3
  obtain ⟨h1, h2⟩ := hf 0
  rw [mul_zero, add_zero] at h1 h2
  rw [pow_zero] at h2
  refine ⟨f0, ?_⟩
  have hcop : Nat.Coprime (3 ^ μ') b0 :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h2.trans hxb.symm⟩

end Collatz.Buchi.R3.Z01
