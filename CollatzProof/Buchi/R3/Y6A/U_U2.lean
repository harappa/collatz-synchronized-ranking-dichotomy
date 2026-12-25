/-
Implementation of module `U_U2` of Theorem `Y6A.y6a`: the 3-adic cover.
Declarations: `pow_cover`, `pow_period`, `cover`.
Written proof: the cover lemma (`cover` below).
This is the only place where `3 ∤ k` is used (`cover`).

Route:
* `pow_period`: by the lifting-the-exponent lemma (`padicValNat.pow_sub_pow`), $\nu_3(u^{3^{M'-\alpha}} - 1) = M'$.
* `pow_cover`: counting. For `s < 3^(M'-α)`, `s ↦ (u^s mod 3^M') / 3^α` is a self-map of `Fin (3^(M'-α))`,
  injective by the lifting-the-exponent lemma and hence surjective (`Finite.surjective_of_injective`). Since `u^s ≡ 1 (mod 3^α)`,
  `u^s mod 3^M' = 3^α · (u^s mod 3^M') / 3^α + 1`.
* `cover`: in ℤ, `(w-1)(z - f t) = -3^ε (W1 3^α ζ + A (u^s - 1))` (`t = 1 + 2s`, `u = k^(2p)`,
  `E = 3^ε E'`, `A = k^l k^p E'`, `f 1 - z = 3^(ε+α) ζ`). With the inverse of `A` modulo `3^M'` (`M' = m + ν - ε`)
  (`Int.gcd_eq_gcd_ab`) build `c ≡ 1 (mod 3^α)`, and take `s ≥ t0` by `pow_cover` and `pow_period`.
  Finally cancel the `3^ν` of `w - 1 = 3^ν W'` (`3 ∤ W'`) and drop `W'` by coprimality.
-/
import CollatzProof.Buchi.R3.Y6A.Statements
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option autoImplicit false

namespace Collatz.Buchi.R3.Y6A.I

open Collatz.Buchi

namespace UU2

/-- The lifting-the-exponent lemma with `y = 1`, `p = 3`: if `u ≡ 1 (mod 3)`, `1 < u` and `n ≠ 0`, then
`ν₃(u^n - 1) = ν₃(u - 1) + ν₃(n)`. -/
lemma val_pow_sub_one (u : ℕ) (hu1 : 1 < u) (hu : u % 3 = 1) (n : ℕ) (hn : n ≠ 0) :
    padicValNat 3 (u ^ n - 1) = padicValNat 3 (u - 1) + padicValNat 3 n := by
  have h := padicValNat.pow_sub_pow (p := 3) (x := u) (y := 1) (by decide) hu1 (by omega)
    (by omega) hn
  simpa using h

/-- The injectivity part: if `a, b < 3^(M' - α)` and `u^a ≡ u^b (mod 3^M')`, then `a = b`. -/
lemma eq_of_pow_modEq (u M' : ℕ) (hu1 : 1 < u) (hu : u % 3 = 1)
    (hM : padicValNat 3 (u - 1) ≤ M') {a b : ℕ} (ha : a < 3 ^ (M' - padicValNat 3 (u - 1)))
    (hb : b < 3 ^ (M' - padicValNat 3 (u - 1))) (h : u ^ a ≡ u ^ b [MOD 3 ^ M']) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha h.symm (by omega)).symm
  have hcop : Nat.Coprime (3 ^ M') (u ^ a) :=
    Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
  have h1 : 1 ≡ u ^ (b - a) [MOD 3 ^ M'] := by
    apply Nat.ModEq.cancel_left_of_coprime hcop
    rw [mul_one, ← pow_add, Nat.add_sub_cancel' hab]
    exact h
  by_contra hne
  have hpos : b - a ≠ 0 := by omega
  have hdvd : 3 ^ M' ∣ u ^ (b - a) - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp h1
  have hne0 : u ^ (b - a) - 1 ≠ 0 := by
    have : 1 < u ^ (b - a) := Nat.one_lt_pow hpos hu1
    omega
  rw [padicValNat_dvd_iff_le hne0, val_pow_sub_one u hu1 hu _ hpos] at hdvd
  have h3 : 3 ^ (M' - padicValNat 3 (u - 1)) ∣ b - a :=
    (padicValNat_dvd_iff_le hpos).mpr (by omega)
  have := Nat.le_of_dvd (by omega) h3
  omega

end UU2

/-- The 3-adic cover by powers (from the lifting-the-exponent lemma `padicValNat.pow_sub_pow`): let `u ≡ 1 (mod 3)`, `1 < u`,
`α = ν₃(u - 1)`, `α ≤ M'`. For every `c ≡ 1 (mod 3^α)` there is `s` with `u^s ≡ c (mod 3^M')`, and
`s` can be chosen again in its class modulo `3^(M' - α)` (`pow_period` below). -/
lemma pow_cover (u M' : ℕ) (hu1 : 1 < u) (hu : u % 3 = 1) (hM : padicValNat 3 (u - 1) ≤ M')
    (c : ℕ) (hc : c ≡ 1 [MOD 3 ^ padicValNat 3 (u - 1)]) : ∃ s, u ^ s ≡ c [MOD 3 ^ M'] := by
  have hα1 : 1 ≤ padicValNat 3 (u - 1) := one_le_padicValNat_of_dvd (by omega) (by omega)
  set α := padicValNat 3 (u - 1) with hα
  set n := 3 ^ (M' - α) with hn
  set A := 3 ^ α with hA
  have hQ : 3 ^ M' = A * n := by
    rw [hA, hn, ← pow_add]
    congr 1
    omega
  have hA1 : 1 < A := Nat.one_lt_pow (by omega) (by norm_num)
  have hQ0 : 0 < 3 ^ M' := by positivity
  -- If `v ≡ 1 (mod 3^α)`, then `v mod 3^M' = 3^α ((v mod 3^M') / 3^α) + 1`
  have hdec : ∀ v, v ≡ 1 [MOD A] → v % 3 ^ M' = A * (v % 3 ^ M' / A) + 1 := by
    intro v hv
    have h1 : v % 3 ^ M' % A = 1 := by
      rw [Nat.mod_mod_of_dvd v (by rw [hQ]; exact dvd_mul_right A n)]
      rw [hv]
      exact Nat.mod_eq_of_lt hA1
    have := Nat.div_add_mod (v % 3 ^ M') A
    omega
  have huA : u ≡ 1 [MOD A] :=
    ((Nat.modEq_iff_dvd' (by omega)).mpr (pow_padicValNat_dvd (p := 3) (n := u - 1))).symm
  have hupow : ∀ s : ℕ, u ^ s ≡ 1 [MOD A] := fun s => by simpa using huA.pow s
  have hlt : ∀ v, v % 3 ^ M' / A < n := fun v =>
    Nat.div_lt_of_lt_mul (by rw [← hQ]; exact Nat.mod_lt _ hQ0)
  let φ : Fin n → Fin n := fun s => ⟨u ^ (s : ℕ) % 3 ^ M' / A, hlt _⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    have hab' : u ^ (a : ℕ) % 3 ^ M' / A = u ^ (b : ℕ) % 3 ^ M' / A := congrArg Fin.val hab
    have hmod : u ^ (a : ℕ) ≡ u ^ (b : ℕ) [MOD 3 ^ M'] := by
      unfold Nat.ModEq
      rw [hdec _ (hupow a), hdec _ (hupow b), hab']
    exact Fin.ext (UU2.eq_of_pow_modEq u M' hu1 hu hM a.isLt b.isLt hmod)
  obtain ⟨s, hs⟩ := Finite.surjective_of_injective hinj ⟨c % 3 ^ M' / A, hlt c⟩
  refine ⟨s, ?_⟩
  have hs' : u ^ (s : ℕ) % 3 ^ M' / A = c % 3 ^ M' / A := congrArg Fin.val hs
  unfold Nat.ModEq
  rw [hdec _ (hupow s), hdec c hc, hs']

/-- Period: if `u ≡ 1 (mod 3)`, `1 < u` and `ν₃(u - 1) ≤ M'`, then `u^(3^(M' - ν₃(u-1))) ≡ 1 (mod 3^M')`. -/
lemma pow_period (u M' : ℕ) (hu1 : 1 < u) (hu : u % 3 = 1) (hM : padicValNat 3 (u - 1) ≤ M') :
    u ^ (3 ^ (M' - padicValNat 3 (u - 1))) ≡ 1 [MOD 3 ^ M'] := by
  have key := UU2.val_pow_sub_one u hu1 hu (3 ^ (M' - padicValNat 3 (u - 1))) (by positivity)
  rw [padicValNat.prime_pow] at key
  have hdvd : 3 ^ M' ∣ u ^ 3 ^ (M' - padicValNat 3 (u - 1)) - 1 := by
    have h := pow_padicValNat_dvd (p := 3) (n := u ^ 3 ^ (M' - padicValNat 3 (u - 1)) - 1)
    rw [key, show padicValNat 3 (u - 1) + (M' - padicValNat 3 (u - 1)) = M' by omega] at h
    exact h
  exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr hdvd).symm

/-- **The cover lemma (`cover`)**: for the family formula of pump-top `(w-1) f t + k^l Bv = (w-1) P + k^(l+p t)(Bv + (w-1) Cv)`
(`w = k^p`, the form of the conclusion of `AutoWF2e.pump_top_val`), let `ρ := ν₃(E) + ν₃(k^(2p) - 1)` (`E = Bv + (w-1)Cv`).
If `ρ ≤ m` and `z ≡ f 1 (mod 3^ρ)`, then for every `t0` there is `t ≥ t0` with `f t ≡ z (mod 3^m)`. -/
lemma cover {k p l P Bv Cv : ℕ} (f : ℕ → ℕ) (hk : 2 ≤ k) (hk3 : ¬ 3 ∣ k) (hp : 1 ≤ p) (hC : 0 < Cv)
    (heq : ∀ t, (k ^ p - 1) * f t + k ^ l * Bv =
      (k ^ p - 1) * P + k ^ (l + p * t) * (Bv + (k ^ p - 1) * Cv))
    (m z : ℕ)
    (hm : padicValNat 3 (Bv + (k ^ p - 1) * Cv) + padicValNat 3 (k ^ (2 * p) - 1) ≤ m)
    (hz : z ≡ f 1 [MOD 3 ^ (padicValNat 3 (Bv + (k ^ p - 1) * Cv) + padicValNat 3 (k ^ (2 * p) - 1))])
    (t0 : ℕ) : ∃ t, t0 ≤ t ∧ f t ≡ z [MOD 3 ^ m] := by
  have hk3' : Nat.Coprime 3 k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hk3
  have hkp : 2 ≤ k ^ p := le_trans hk (Nat.le_self_pow (by omega) k)
  have hkp3 : ¬ 3 ∣ k ^ p := fun h => hk3 (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h)
  -- Name the natural-number quantities
  generalize hW1 : k ^ p - 1 = W1 at heq hm hz
  have hW1pos : 1 ≤ W1 := by omega
  generalize hE : Bv + W1 * Cv = E at heq hm hz
  have hE0 : E ≠ 0 := by
    have : 0 < W1 * Cv := Nat.mul_pos (by omega) hC
    omega
  generalize hu : k ^ (2 * p) = u at hm hz
  have hu_eq : u = (k ^ p) ^ 2 := by rw [← hu, ← pow_mul, mul_comm]
  have hu1 : 1 < u := by
    rw [hu_eq]
    nlinarith
  have hu3 : u % 3 = 1 := by
    rw [hu_eq, Nat.pow_mod]
    have : k ^ p % 3 = 1 ∨ k ^ p % 3 = 2 := by omega
    rcases this with h | h <;> rw [h]
  generalize hε : padicValNat 3 E = ε at hm hz
  generalize hα : padicValNat 3 (u - 1) = α at hm hz
  -- `E = 3^ε E'` (`3 ∤ E'`), `W1 = 3^ν W'` (`3 ∤ W'`)
  obtain ⟨E', hE'⟩ : 3 ^ ε ∣ E := hε ▸ pow_padicValNat_dvd
  have hE'3 : ¬ 3 ∣ E' := by
    rintro ⟨r, rfl⟩
    exact pow_succ_padicValNat_not_dvd (p := 3) hE0 ⟨r, by rw [hε, hE', pow_succ]; ring⟩
  obtain ⟨ν, hν⟩ : ∃ ν, padicValNat 3 W1 = ν := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : 3 ^ ν ∣ W1 := hν ▸ pow_padicValNat_dvd
  have hW'3 : ¬ 3 ∣ W' := by
    rintro ⟨r, rfl⟩
    exact pow_succ_padicValNat_not_dvd (p := 3) (n := W1) (by omega)
      ⟨r, by rw [hν, hW', pow_succ]; ring⟩
  -- The modulus `3^M'`, `M' = m + ν - ε`
  obtain ⟨M', hM'⟩ : ∃ M', M' = m + ν - ε := ⟨_, rfl⟩
  have hαM : α ≤ M' := by omega
  have hM'ε : M' + ε = m + ν := by omega
  -- The inverse of `A = k^l k^p E'` modulo `3^M'`
  have hAcop : Nat.Coprime (k ^ l * k ^ p * E') (3 ^ M') := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    exact Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hk3') (Nat.Coprime.pow_right _ hk3'))
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hE'3)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ,
      (1 : ℤ) = (k : ℤ) ^ l * (k : ℤ) ^ p * (E' : ℤ) * a + (3 : ℤ) ^ M' * b := by
    have hg := Int.gcd_eq_gcd_ab ((k ^ l * k ^ p * E' : ℕ) : ℤ) ((3 ^ M' : ℕ) : ℤ)
    rw [Int.gcd_natCast_natCast, Nat.Coprime.gcd_eq_one hAcop] at hg
    push_cast at hg
    exact ⟨_, _, hg⟩
  -- `f 1 - z = 3^(ε+α) ζ`
  obtain ⟨ζ, hζ⟩ := Nat.modEq_iff_dvd.mp hz
  push_cast at hζ
  rw [pow_add] at hζ
  -- The target class `c`
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = -a * (W1 : ℤ) * ζ := ⟨_, rfl⟩
  have hQ0 : ((3 : ℤ) ^ M') ≠ 0 := pow_ne_zero _ (by norm_num)
  have hxnn : 0 ≤ x % (3 : ℤ) ^ M' := Int.emod_nonneg x hQ0
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 1 + 3 ^ α * (x % (3 : ℤ) ^ M').toNat := ⟨_, rfl⟩
  have hc1 : c ≡ 1 [MOD 3 ^ α] := by
    refine ((Nat.modEq_iff_dvd' (by omega)).mpr ?_).symm
    rw [hc, Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  have hcZ : (c : ℤ) = 1 + 3 ^ α * (x % (3 : ℤ) ^ M') := by
    rw [hc]
    push_cast
    rw [Int.toNat_of_nonneg hxnn]
  -- `s ≡ s₀ (mod 3^(M'-α))`, `s ≥ t0`
  obtain ⟨s₀, hs₀⟩ := pow_cover u M' hu1 hu3 (hα ▸ hαM) c (hα ▸ hc1)
  have hper := pow_period u M' hu1 hu3 (hα ▸ hαM)
  rw [hα] at hper
  obtain ⟨s, hs⟩ : ∃ s, s = s₀ + 3 ^ (M' - α) * t0 := ⟨_, rfl⟩
  have hus : u ^ s ≡ c [MOD 3 ^ M'] := by
    rw [hs, pow_add, pow_mul]
    have := hper.pow t0
    rw [one_pow] at this
    simpa using hs₀.mul this
  refine ⟨1 + 2 * s, ?_, ?_⟩
  · have : t0 ≤ 3 ^ (M' - α) * t0 := Nat.le_mul_of_pos_left t0 (by positivity)
    omega
  -- The main computation (ℤ)
  rw [Nat.modEq_iff_dvd]
  push_cast
  obtain ⟨y, hy⟩ := Nat.modEq_iff_dvd.mp hus
  push_cast at hy
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (heq (1 + 2 * s))
  have h2 := congrArg (Nat.cast : ℕ → ℤ) (heq 1)
  push_cast at h1 h2
  have huZ : (u : ℤ) = (k : ℤ) ^ (2 * p) := by rw [← hu]; push_cast; ring
  have hpow : (k : ℤ) ^ (l + p * (1 + 2 * s)) = (k : ℤ) ^ l * (k : ℤ) ^ p * (u : ℤ) ^ s := by
    rw [huZ, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  have hpow1 : (k : ℤ) ^ (l + p * 1) = (k : ℤ) ^ l * (k : ℤ) ^ p := by rw [mul_one, pow_add]
  rw [hpow] at h1
  rw [hpow1] at h2
  have hE'Z : (E : ℤ) = 3 ^ ε * (E' : ℤ) := by rw [hE']; push_cast; ring
  have hW'Z : (W1 : ℤ) = 3 ^ ν * (W' : ℤ) := by rw [hW']; push_cast; ring
  have hemod := Int.emod_def x ((3 : ℤ) ^ M')
  -- Step A: the formula for the difference
  have stepA : (W1 : ℤ) * ((f (1 + 2 * s) : ℤ) - f 1) =
      (k : ℤ) ^ l * (k : ℤ) ^ p * E * ((u : ℤ) ^ s - 1) := by
    linarith [h1, h2]
  -- Step B
  have stepB : (W1 : ℤ) * ((z : ℤ) - f (1 + 2 * s)) =
      -(3 ^ ε * ((W1 : ℤ) * 3 ^ α * ζ + (k : ℤ) ^ l * (k : ℤ) ^ p * E' * ((u : ℤ) ^ s - 1))) := by
    have e1 : (W1 : ℤ) * ((f 1 : ℤ) - z) = (W1 : ℤ) * (3 ^ ε * 3 ^ α * ζ) := by rw [hζ]
    have e3 : (k : ℤ) ^ l * (k : ℤ) ^ p * ((u : ℤ) ^ s - 1) * E =
        (k : ℤ) ^ l * (k : ℤ) ^ p * ((u : ℤ) ^ s - 1) * (3 ^ ε * E') := by rw [hE'Z]
    linarith [e1, stepA, e3]
  -- Step C: vanishes modulo `3^M'`
  have stepC : (W1 : ℤ) * 3 ^ α * ζ + (k : ℤ) ^ l * (k : ℤ) ^ p * E' * ((u : ℤ) ^ s - 1) =
      (3 : ℤ) ^ M' * (3 ^ α * b * W1 * ζ - 3 ^ α * ((k : ℤ) ^ l * (k : ℤ) ^ p * E') * (x / 3 ^ M')
        - (k : ℤ) ^ l * (k : ℤ) ^ p * E' * y) := by
    have e1 : ((k : ℤ) ^ l * (k : ℤ) ^ p * E') * ((c : ℤ) - (u : ℤ) ^ s) =
        ((k : ℤ) ^ l * (k : ℤ) ^ p * E') * (3 ^ M' * y) := by rw [hy]
    have e2 : ((k : ℤ) ^ l * (k : ℤ) ^ p * E') * (c : ℤ) =
        ((k : ℤ) ^ l * (k : ℤ) ^ p * E') * (1 + 3 ^ α * (x % (3 : ℤ) ^ M')) := by rw [hcZ]
    have e3 : (3 ^ α * ((k : ℤ) ^ l * (k : ℤ) ^ p * E')) * (x % (3 : ℤ) ^ M') =
        (3 ^ α * ((k : ℤ) ^ l * (k : ℤ) ^ p * E')) * (x - 3 ^ M' * (x / 3 ^ M')) := by rw [hemod]
    have e4 : (3 ^ α * ((k : ℤ) ^ l * (k : ℤ) ^ p * E')) * x =
        (3 ^ α * ((k : ℤ) ^ l * (k : ℤ) ^ p * E')) * (-a * (W1 : ℤ) * ζ) := by rw [hx]
    have e5 : (3 ^ α * (W1 : ℤ) * ζ) * 1 =
        (3 ^ α * (W1 : ℤ) * ζ) * ((k : ℤ) ^ l * (k : ℤ) ^ p * (E' : ℤ) * a + (3 : ℤ) ^ M' * b) := by
      rw [← hab]
    linarith [e1, e2, e3, e4, e5]
  -- Step D: cancel `3^ν`
  have hpowrel : (3 : ℤ) ^ ε * 3 ^ M' = 3 ^ ν * 3 ^ m := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = 3 ^ α * b * W1 * ζ - 3 ^ α * ((k : ℤ) ^ l * (k : ℤ) ^ p * E') *
      (x / 3 ^ M') - (k : ℤ) ^ l * (k : ℤ) ^ p * E' * y := ⟨_, rfl⟩
  have hkey : (W' : ℤ) * ((z : ℤ) - f (1 + 2 * s)) = (3 : ℤ) ^ m * (-Y) := by
    apply mul_left_cancel₀ (pow_ne_zero ν (by norm_num : (3 : ℤ) ≠ 0))
    have f1 : (W1 : ℤ) * ((z : ℤ) - f (1 + 2 * s)) = 3 ^ ν * (W' : ℤ) * ((z : ℤ) - f (1 + 2 * s)) := by
      rw [hW'Z]
    have f2 : (3 : ℤ) ^ ε * ((W1 : ℤ) * 3 ^ α * ζ + (k : ℤ) ^ l * (k : ℤ) ^ p * E' * ((u : ℤ) ^ s - 1))
        = 3 ^ ε * ((3 : ℤ) ^ M' * (3 ^ α * b * W1 * ζ - 3 ^ α * ((k : ℤ) ^ l * (k : ℤ) ^ p * E') *
          (x / 3 ^ M') - (k : ℤ) ^ l * (k : ℤ) ^ p * E' * y)) := by rw [stepC]
    have f3 : (3 : ℤ) ^ ε * 3 ^ M' * Y = 3 ^ ε * 3 ^ M' * (3 ^ α * b * W1 * ζ -
        3 ^ α * ((k : ℤ) ^ l * (k : ℤ) ^ p * E') * (x / 3 ^ M') - (k : ℤ) ^ l * (k : ℤ) ^ p * E' * y) := by
      rw [hY]
    have f4 : (3 : ℤ) ^ ε * 3 ^ M' * Y = 3 ^ ν * 3 ^ m * Y := by rw [hpowrel]
    linarith [stepB, f1, f2, f3, f4]
  -- Drop `W'` using `3 ∤ W'`
  have hgcd : Int.gcd ((3 : ℤ) ^ m) (W' : ℤ) = 1 := by
    have : ((3 : ℤ) ^ m) = ((3 ^ m : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.gcd_natCast_natCast]
    exact Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hW'3))
  exact Int.dvd_of_dvd_mul_right_of_gcd_one ⟨-Y, hkey⟩ hgcd

end Collatz.Buchi.R3.Y6A.I
