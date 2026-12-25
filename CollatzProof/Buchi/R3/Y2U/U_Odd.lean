/-
Implementation of module `U_Odd` of `R3/Y2U` (theorem `Y2U.y2u`).
Source: a copy of `autoWF_odd` in `CollatzProof/Buchi/AutoWFOdd.lean` (from line 360), from the "pumping with value formulas" on.
Changes (case (Ao) of the paper's proof): `x0 := x`, and acceptance itself, `hf`, is used instead of `hfR` (recognition of `≺`).
The length of the climb is `exists_three_pow_gt (C * 2 ^ ρ)`, and the lower limit of the covering `cover` is `0`. Since `z` is accepted, the hypothesis `hx` gives
`T^[K+ρ] z ≤ C (z+1)`, while `T^[K+ρ] z = 3^K q - 1` and `z + 1 ≤ 2^ρ 2^K q`, a contradiction.
Finite lower sets, `lemmaB_order`, `len_le_of_rel_fin`, `horbit`, transitivity, well-foundedness, and descent are not used.
-/
import CollatzProof.Buchi.AutoWFOdd

set_option autoImplicit false

namespace Collatz.Buchi.R3.Y2U

open Collatz.Buchi

universe u

open Collatz.Buchi.AutoWF in
/-- Case (Ao) of the paper's proof: odd bases. If the deviations of all points accepted for the sequence `x` are at most `C`, there is no long accepted point.
Neither transitivity, well-foundedness, descent, nor `≺` is used (the hypothesis is placed directly on the accepted points). -/
theorem odd_case {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hodd : k % 2 = 1)
    (N : DFA (ℕ × ℕ) τ) (C x : ℕ)
    (hx : ∀ z, encPair k z x ∈ N.accepts → ∀ i, T^[i] z ≤ C * (z + 1))
    (y : ℕ) (hacc : encPair k y x ∈ N.accepts)
    (hlen : (Nat.digits k x).length + Fintype.card τ < (Nat.digits k y).length) : False := by
  have hk : 2 ≤ k := by omega
  -- pumping with value formulas
  obtain ⟨f, β, p, hβ, hp, hf, hrec⟩ := pump_pad_val hk N hacc hlen
  -- restrict to even t: f (2 s) = f 0 + γ gs u s
  set u := k ^ (2 * p) with hu
  set γ := β * (1 + k ^ p) with hγ
  have hz : ∀ s, f (2 * s) = f 0 + γ * gs u s := by
    intro s
    induction s with
    | zero => simp [gs]
    | succ s ih =>
      have h2 : 2 * (s + 1) = (2 * s + 1) + 1 := by ring
      rw [h2, hrec, hrec, ih, gs]
      have e1 : k ^ (p * (2 * s)) = u ^ s := by rw [hu, ← pow_mul]; congr 1; ring
      have e2 : k ^ (p * (2 * s + 1)) = k ^ p * u ^ s := by
        rw [hu, ← pow_mul, ← pow_add]; congr 1; ring
      rw [e1, e2, hγ]; ring
  have hu4 : u % 4 = 1 := by
    have hkp : k ^ p % 2 = 1 := by rw [Nat.pow_mod, hodd]; simp
    obtain ⟨j, hj⟩ : ∃ j, k ^ p = 2 * j + 1 := ⟨k ^ p / 2, by omega⟩
    have : u = 4 * (j * j + j) + 1 := by rw [hu, pow_mul', hj]; ring
    omega
  -- γ = 2^ρ γ'
  have hγ0 : γ ≠ 0 := by
    rw [hγ]; exact Nat.mul_ne_zero (by omega) (by positivity)
  obtain ⟨ρ, γ', hγ'odd, hγeq⟩ := Nat.exists_eq_two_pow_mul_odd hγ0
  have hγ'1 : γ' % 2 = 1 := Nat.odd_iff.mp hγ'odd
  obtain ⟨e, he⟩ := T_iter_add ρ (f 0)
  -- the length K of the climb
  obtain ⟨K, hK2, hKbig⟩ := exists_three_pow_gt (C * 2 ^ ρ)
  -- by the 2-adic covering, a point that is -1 mod 2^K after ρ steps
  have ha : (3 ^ e * γ') % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, hγ'1]; simp
  obtain ⟨s, -, q, hq⟩ :=
    cover u hu4 (3 ^ e * γ') (T^[ρ] (f 0) + 1) ha K 0
  set z := f (2 * s) with hzdef
  have hzval : z = f 0 + 2 ^ ρ * (γ' * gs u s) := by
    rw [hzdef, hz, hγeq]; ring
  have hTρ : T^[ρ] z = T^[ρ] (f 0) + 3 ^ e * (γ' * gs u s) := by
    rw [hzval, he]
  have hm : T^[ρ] z + 1 = 2 ^ K * q := by
    rw [hTρ, ← hq]; ring
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0] at hm; simp at hm
    · exact h0
  have hTρ' : T^[ρ] z = 2 ^ K * q - 1 := by omega
  have hTK : T^[K + ρ] z = 3 ^ K * q - 1 := by
    rw [Function.iterate_add_apply, hTρ', T_iter_mersenne_mul K q hq1 K le_rfl]
    simp
  -- z is accepted, so its deviation is at most C
  have hval := hx z (hf (2 * s)) (K + ρ)
  rw [hTK] at hval
  -- the arithmetic contradiction
  have hzle := le_two_pow_T_iter ρ z
  have hz1 : z + 1 ≤ 2 ^ ρ * (2 ^ K * q) := by
    have h1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
    calc z + 1 ≤ 2 ^ ρ * T^[ρ] z + 2 ^ ρ := by omega
      _ = 2 ^ ρ * (T^[ρ] z + 1) := by ring
      _ = 2 ^ ρ * (2 ^ K * q) := by rw [hm]
  have hb1 : C * (z + 1) ≤ C * 2 ^ ρ * 2 ^ K * q := by
    calc C * (z + 1) ≤ C * (2 ^ ρ * (2 ^ K * q)) := Nat.mul_le_mul_left _ hz1
      _ = C * 2 ^ ρ * 2 ^ K * q := by ring
  have hb2 : C * 2 ^ ρ * 2 ^ K * q < (3 ^ K - 1) * q :=
    Nat.mul_lt_mul_of_pos_right hKbig (by omega)
  have hb3 : (3 ^ K - 1) * q = 3 ^ K * q - q := by rw [Nat.sub_mul, one_mul]
  omega

end Collatz.Buchi.R3.Y2U
