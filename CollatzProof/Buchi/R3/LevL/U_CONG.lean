/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_CONG`.
Written proof: the 2-adic congruences at the start of the written proof
(in the form with $\mathbb Z_2$ replaced by rationals with odd denominators).
The auxiliary lemmas are in the namespace `UCONG`.
-/
import CollatzProof.Buchi.R3.LevL.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UCONG

theorem oddDen_add {a b : ℚ} (ha : Odd a.den) (hb : Odd b.den) : Odd (a + b).den :=
  Odd.of_dvd_nat (ha.mul hb) (Rat.add_den_dvd a b)

theorem oddDen_mul {a b : ℚ} (ha : Odd a.den) (hb : Odd b.den) : Odd (a * b).den :=
  Odd.of_dvd_nat (ha.mul hb) (Rat.mul_den_dvd a b)

theorem oddDen_neg {a : ℚ} (ha : Odd a.den) : Odd (-a).den := by
  rwa [Rat.neg_den]

theorem oddDen_intCast (n : ℤ) : Odd (n : ℚ).den := by
  simp

theorem oddDen_natCast (n : ℕ) : Odd (n : ℚ).den := by
  simp

theorem oddDen_inv_nat {a : ℕ} (ha : Odd a) : Odd (a : ℚ)⁻¹.den := by
  rw [Rat.inv_natCast_den]; split_ifs <;> simp_all

theorem two_pow_ne (n : ℕ) : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero

end UCONG

open UCONG

/-- Symmetry. -/
theorem cong2_symm {n : ℕ} {y y' : ℚ} (h : Cong2 n y y') : Cong2 n y' y := by
  unfold Cong2 at *
  have : (y' - y) / 2 ^ n = -((y - y') / 2 ^ n) := by ring
  rw [this]; exact oddDen_neg h

/-- Transitivity. -/
theorem cong2_trans {n : ℕ} {a b c : ℚ} (h₁ : Cong2 n a b) (h₂ : Cong2 n b c) : Cong2 n a c := by
  unfold Cong2 at *
  have : (a - c) / 2 ^ n = (a - b) / 2 ^ n + (b - c) / 2 ^ n := by ring
  rw [this]; exact oddDen_add h₁ h₂

/-- Weakening the modulus. -/
theorem cong2_mono {n n' : ℕ} {a b : ℚ} (hn : n ≤ n') (h : Cong2 n' a b) : Cong2 n a b := by
  unfold Cong2 at *
  have h2 : (2 : ℚ) ^ n' = 2 ^ n * 2 ^ (n' - n) := by rw [← pow_add, Nat.add_sub_cancel' hn]
  have : (a - b) / 2 ^ n = (a - b) / 2 ^ n' * (((2 ^ (n' - n) : ℕ) : ℤ) : ℚ) := by
    push_cast
    rw [h2]
    field_simp
  rw [this]; exact oddDen_mul h (oddDen_intCast _)

/-- Multiplying by a number with odd denominator. -/
theorem cong2_mul {n : ℕ} {a b q : ℚ} (hq : Odd q.den) (h : Cong2 n a b) : Cong2 n (q * a) (q * b) := by
  unfold Cong2 at *
  have : (q * a - q * b) / 2 ^ n = q * ((a - b) / 2 ^ n) := by ring
  rw [this]; exact oddDen_mul hq h

/-- Congruence transfers oddness of the denominator. -/
theorem oddDen_of_cong2 {n : ℕ} {a b : ℚ} (hb : Odd b.den) (h : Cong2 n a b) : Odd a.den := by
  unfold Cong2 at h
  have : a = b + (a - b) / 2 ^ n * (((2 ^ n : ℕ) : ℤ) : ℚ) := by
    push_cast; field_simp; ring
  rw [this]; exact oddDen_add hb (oddDen_mul h (oddDen_intCast _))

/-- On integers, ordinary congruence. -/
theorem cong2_int_iff (n : ℕ) (x y : ℤ) : Cong2 n (x : ℚ) (y : ℚ) ↔ x ≡ y [ZMOD 2 ^ n] := by
  unfold Cong2
  rw [Int.modEq_iff_dvd]
  constructor
  · intro h
    set q : ℚ := ((x : ℚ) - y) / 2 ^ n with hq
    have hxy : ((x - y : ℤ) : ℚ) = (((2 ^ n : ℤ) : ℚ)) * q := by
      rw [hq]; push_cast; field_simp
    have hnum : ((x - y : ℤ) : ℚ) * (q.den : ℚ) = ((2 ^ n * q.num : ℤ) : ℚ) := by
      rw [hxy]; push_cast
      rw [mul_assoc, Rat.mul_den_eq_num]
    have hint : (x - y) * (q.den : ℤ) = 2 ^ n * q.num := by exact_mod_cast hnum
    have hcop : IsCoprime ((2 : ℤ) ^ n) (q.den : ℤ) := by
      apply IsCoprime.pow_left
      have : Nat.Coprime 2 q.den := Nat.coprime_two_left.2 h
      exact Nat.isCoprime_iff_coprime.2 this
    have h1 : (2 : ℤ) ^ n ∣ (x - y) * (q.den : ℤ) := ⟨q.num, hint⟩
    have h2 : (2 : ℤ) ^ n ∣ x - y := hcop.dvd_of_dvd_mul_right h1
    have : y - x = -(x - y) := by ring
    rw [this]; exact (dvd_neg).2 h2
  · rintro ⟨k, hk⟩
    have : ((x : ℚ) - y) / 2 ^ n = ((-k : ℤ) : ℚ) := by
      have hk' : ((y - x : ℤ) : ℚ) = ((2 ^ n * k : ℤ) : ℚ) := by rw [hk]
      push_cast at hk'
      field_simp
      push_cast
      linarith
    rw [this]; exact oddDen_intCast _

/-- On natural numbers, ordinary congruence. -/
theorem cong2_nat_iff (n x y : ℕ) : Cong2 n (x : ℚ) (y : ℚ) ↔ x ≡ y [MOD 2 ^ n] := by
  have := cong2_int_iff n (x : ℤ) (y : ℤ)
  push_cast at this
  rw [this, ← Int.natCast_modEq_iff]
  push_cast; rfl

/-- The residue modulo $2^n$ is unique. -/
theorem cong2_residue_unique {n : ℕ} {y : ℚ} {r r' : ℕ} (hr : r < 2 ^ n) (hr' : r' < 2 ^ n)
    (h : Cong2 n y (r : ℚ)) (h' : Cong2 n y (r' : ℚ)) : r = r' := by
  have hc := (cong2_nat_iff n r r').1 (cong2_trans (cong2_symm h) h')
  unfold Nat.ModEq at hc
  rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at hc

/-- Values and valuations. -/
theorem cong2_iff_padicValRat (n : ℕ) {y y' : ℚ} (hne : y ≠ y') :
    Cong2 n y y' ↔ (n : ℤ) ≤ padicValRat 2 (y - y') := by
  unfold Cong2
  have hq : y - y' ≠ 0 := sub_ne_zero.2 hne
  set q : ℚ := (y - y') / 2 ^ n with hqdef
  have hq0 : q ≠ 0 := div_ne_zero hq (two_pow_ne n)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : padicValRat 2 q = padicValRat 2 (y - y') - n := by
    rw [hqdef, padicValRat.div hq (two_pow_ne n), padicValRat.pow]
    have : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
    rw [this, mul_one]
  have key : Odd q.den ↔ 0 ≤ padicValRat 2 q := by
    rw [padicValRat_def]
    constructor
    · intro h
      have : ¬ 2 ∣ q.den := Nat.two_dvd_ne_zero.2 (Nat.odd_iff.1 h)
      rw [padicValNat.eq_zero_of_not_dvd this]; simp
    · intro h
      by_contra hodd
      have h2 : 2 ∣ q.den := by
        rcases Nat.even_or_odd q.den with he | ho
        · exact even_iff_two_dvd.1 he
        · exact absurd ho hodd
      have hnum : ¬ ((2 : ℕ) : ℤ) ∣ q.num := by
        intro hn
        have h3 : 2 ∣ q.num.natAbs := by
          have := Int.natAbs_dvd_natAbs.2 hn; simpa using this
        have h4 := Nat.dvd_gcd h3 h2
        rw [q.reduced] at h4
        norm_num at h4
      have h1 := one_le_padicValNat_of_dvd (p := 2) q.den_nz h2
      rw [padicValInt.eq_zero_of_not_dvd hnum] at h
      omega
  rw [key, hv]; omega

/-- The multipliers of the family are odd (`AllD2` and (F1)). -/
theorem coefA_odd {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (s : Fin (2 ^ m)) : g.coefA s % 2 = 1 := by
  have h2M : 2 ∣ 2 ^ m := by
    obtain ⟨β, hβ, hβd⟩ := hd s
    have := (g.F2 s β hβ).2; rwa [hβd] at this
  obtain ⟨β, hβ, -⟩ := hd s
  rw [g.coefA_of hβ]
  have hc := (g.F1 s β hβ).2
  exact Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right h2M hc))

/-- In the family, $\prod d = 2^L$. -/
theorem prodD_eq {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (L : ℕ) (p : ℕ → Fin (2 ^ m)) :
    g.prodD L p = 2 ^ L := by
  unfold FMap.prodD
  rw [Finset.prod_congr rfl (fun i _ => (show g.coefD (p i) = 2 from by
    obtain ⟨β, hβ, hβd⟩ := hd (p i); rw [g.coefD_of hβ, hβd]))]
  simp

/-- The product of the multipliers is odd. -/
theorem prodA_odd {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (L : ℕ) (p : ℕ → Fin (2 ^ m)) :
    Odd (g.prodA L p) := by
  unfold FMap.prodA
  exact Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    (fun i _ => Nat.odd_iff.2 (coefA_odd g hd (p i)))

/-- For an expanding closed walk, $2^L < \Pi$. -/
theorem prodA_gt {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {L : ℕ} {p : ℕ → Fin (2 ^ m)}
    (hp : ExpandingWalk g L p) : 2 ^ L < g.prodA L p := by
  have := hp.2; rwa [prodD_eq g hd] at this

/-- One step preserves 2-adic congruence, lowering it by one. -/
theorem cong2_phiQ {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (s : Fin (2 ^ m)) {n : ℕ} {y y' : ℚ}
    (h : Cong2 (n + 1) y y') : Cong2 n (phiQ g s y) (phiQ g s y') := by
  unfold Cong2 at *
  have : (phiQ g s y - phiQ g s y') / 2 ^ n = ((g.coefA s : ℤ) : ℚ) * ((y - y') / 2 ^ (n + 1)) := by
    unfold phiQ; push_cast; field_simp; ring
  rw [this]; exact oddDen_mul (oddDen_intCast _) h

/-- Conversely, congruence of the images under one step gives congruence one higher ($A_s$ is odd). -/
theorem cong2_of_phiQ {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (s : Fin (2 ^ m)) {n : ℕ} {y y' : ℚ}
    (h : Cong2 n (phiQ g s y) (phiQ g s y')) : Cong2 (n + 1) y y' := by
  unfold Cong2 at *
  have hA : Odd (g.coefA s) := Nat.odd_iff.2 (coefA_odd g hd s)
  have hA0 : (g.coefA s : ℚ) ≠ 0 := by
    have : g.coefA s ≠ 0 := by rintro h0; rw [h0] at hA; exact (Nat.not_odd_zero hA)
    exact_mod_cast this
  have : (y - y') / 2 ^ (n + 1) = (g.coefA s : ℚ)⁻¹ * ((phiQ g s y - phiQ g s y') / 2 ^ n) := by
    unfold phiQ; field_simp; ring
  rw [this]; exact oddDen_mul (oddDen_inv_nat hA) h

end Collatz.Buchi.R3.LevL
