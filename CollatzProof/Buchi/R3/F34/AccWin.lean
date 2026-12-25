import CollatzProof.Buchi.R3.F34.Statements

/-!
# The (Seg$_D$′) form of the theorem on returns to residue classes (`thm:acc`) and the (Ch$_{r,B}$) form of `thm:window` (accompanying paper)

Transitivity is not assumed. The proofs of `AutoWFAcc.lean` and `AutoWFWindow.lean` are copied, with the uses of transitivity replaced as follows.

1. The chains `chain'` and `chainW` are exactly the hypotheses (Seg$_D$′) and (Ch$_{r,B}$).
2. Excursion of the family points (`hB` in `key_acc` and `key_W`): the induction predicate becomes "the excursion is at most `C` at the points at good
   times" (`l3c_PD`, `l3c_PW`) (the P device). A point at a good time `s ≥ 1` is `≺` the starting point by hypothesis, so the induction hypothesis applies.
3. Even bases that are not powers of 2 (`core_even`): the minimal element is taken in
   `G' = {x | ∃ s, (s = 0 ∨ T^s x ≺ x) ∧ {w | w ≺ T^s x} is infinite}` (`l3c_min_G'`, the $G'$ device).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F34

open Collatz.Buchi AutoWF AutoWF2e

universe u

/-! ## Common to the two sections below: the $G'$ device -/

/-- Replacing the minimal element. Transitivity is not used: for a minimal element `x` of `G'`, a point at a good time `s ≥ 1` is `≺ x`, hence
not in `G'`; in particular its lower set is finite. Hence the lower set of `x` itself is infinite. -/
lemma l3c_min_G' {R : ℕ → ℕ → Prop} (hwf : WellFounded R)
    (hne : ∃ x s, (s = 0 ∨ R (T^[s] x) x) ∧ ¬ {w | R w (T^[s] x)}.Finite) :
    ∃ x0, ¬ {w | R w x0}.Finite ∧
      ∀ y, R y x0 → ∀ s, (s = 0 ∨ R (T^[s] y) y) → {w | R w (T^[s] y)}.Finite := by
  obtain ⟨x, hx, hmin⟩ := hwf.has_min
    {x | ∃ s, (s = 0 ∨ R (T^[s] x) x) ∧ ¬ {w | R w (T^[s] x)}.Finite} hne
  obtain ⟨s0, hs0, hinf⟩ := hx
  have hgood : ∀ y, R y x → ∀ s, (s = 0 ∨ R (T^[s] y) y) → {w | R w (T^[s] y)}.Finite := by
    intro y hy s hs
    by_contra h
    exact hmin y ⟨s, hs, h⟩ hy
  rcases hs0 with h0 | hR
  · subst h0
    exact ⟨x, hinf, hgood⟩
  · exact absurd (hgood _ hR 0 (Or.inl rfl)) hinf

/-! ## The (Seg$_D$′) form -/

section accSeg

open AutoWFAccAux

variable {D : Set ℕ}

/-- The induction predicate: at the orbit points that lie in `D` and exceed 2, the excursion is at most `C`. -/
def l3c_PD (D : Set ℕ) (C z : ℕ) : Prop :=
  ∀ s, T^[s] z ∈ D → 2 < T^[s] z → ∀ i, T^[i] (T^[s] z) ≤ C * (T^[s] z + 1)

/-- The restriction `R_D` preserves (Seg$_D$′). -/
lemma l3c_segD_restrict {R : ℕ → ℕ → Prop} (h : SegD D R) :
    SegD D (fun y x => R y x ∧ y ∈ D ∧ x ∈ D) :=
  fun z s hz hs hsD h2 => ⟨h z s hz hs hsD h2, hsD, hz⟩

/-- Every orbit reaches a value at most 2 (well-foundedness and (Seg$_D$′)). -/
lemma l3c_orbit_hits {R : ℕ → ℕ → Prop} (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hwf : WellFounded R)
    (hseg : SegD D R) : ∀ z, ∃ j, T^[j] z ≤ 2 := by
  have hD : ∀ w, w ∈ D → ∃ j, T^[j] w ≤ 2 := by
    intro w
    refine WellFounded.induction hwf (C := fun w => w ∈ D → ∃ j, T^[j] w ≤ 2) w ?_
    intro w ih hw
    by_cases h2 : w ≤ 2
    · exact ⟨0, h2⟩
    · obtain ⟨j, hj⟩ := AutoWFAccAux.exists_return hodd w (by omega)
      by_cases hj2 : T^[j] w ≤ 2
      · exact ⟨j, hj2⟩
      · obtain ⟨j', hj'⟩ := ih _ (hseg w j hw hj.1 hj.2.1 (by omega)) hj.2.1
        exact ⟨j' + j, by rw [Function.iterate_add_apply]; exact hj'⟩
  intro z
  rcases Nat.eq_zero_or_pos z with h0 | hpos
  · exact ⟨0, by simp [h0]⟩
  · obtain ⟨s, hs⟩ := AutoWFAccAux.exists_D hodd z hpos
    obtain ⟨j, hj⟩ := hD _ hs
    exact ⟨j + s, by rw [Function.iterate_add_apply]; exact hj⟩

/-- **`l3c_key_acc`** (a copy of `key`; only the source of the bound `hB` on the excursion of the family orbits changes: the observation of step 3, `excT`). -/
theorem l3c_key_acc {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (C x : ℕ) (hx : ∀ z, R z x → l3c_PD D C z) (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    3 ^ Drift2.q (y : ℤ) 1 (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1))) <
      (2 ^ e) ^ Fintype.card τ := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  obtain ⟨f, l, p, P, Bv, Cv, hp1, hpc, hl, hCv, hacc, hf1, hval, hlow⟩ :=
    pump_top_val hk N ((hN y x).mpr hy) hlen
  have hfR : ∀ t, R (f t) x := fun t => (hN (f t) x).mp (hacc t)
  have hpow : ∀ n, (2 ^ e) ^ n = 2 ^ (e * n) := fun n => by rw [← pow_mul]
  have hep : 1 ≤ e * p := Nat.mul_pos he hp1
  have hkp : 2 ≤ (2 ^ e) ^ p := by
    rw [hpow]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (e * p) := Nat.pow_le_pow_right (by norm_num) hep
  obtain ⟨bN, hbN⟩ : ∃ bN, (2 ^ e) ^ p - 1 = bN := ⟨_, rfl⟩
  rw [hbN] at hval
  have hbN1 : bN + 1 = (2 ^ e) ^ p := by omega
  have hbodd : bN % 2 = 1 := by
    have : (2 ^ e) ^ p % 2 = 0 := by
      rw [hpow]
      obtain ⟨j, hj⟩ : ∃ j, e * p = j + 1 := ⟨e * p - 1, by omega⟩
      rw [hj, pow_succ]; simp
    omega
  have hbz : (bN : ℤ) % 2 = 1 := by omega
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, Bv + bN * Cv = β₀ := ⟨_, rfl⟩
  rw [hβ₀] at hval
  have hβ : 0 < β₀ := by
    rw [← hβ₀]
    have : 1 ≤ bN := by omega
    have : 1 ≤ bN * Cv := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  set a : ℤ := (bN : ℤ) * P - 2 ^ (e * l) * Bv with ha
  have hfam : ∀ t, (bN : ℤ) * (f t : ℤ) = a + 2 ^ (e * l + e * p * t) * (β₀ : ℤ) := by
    intro t
    have h1 := hval t
    rw [hpow, hpow] at h1
    have h2 : ((bN * f t + 2 ^ (e * l) * Bv : ℕ) : ℤ) =
        ((bN * P + 2 ^ (e * (l + p * t)) * β₀ : ℕ) : ℤ) := by rw [h1]
    push_cast at h2
    rw [ha, show e * l + e * p * t = e * (l + p * t) by ring]
    linarith
  have hlow' : ∀ t, 2 ^ (e * l + e * p * t) ≤ f t := by
    intro t
    have := hlow t
    rwa [hpow, show e * (l + p * t) = e * l + e * p * t by ring] at this
  -- Step 3: the excursion is at most `C + 2` at every point of the `T`-orbit of a family point
  have hB : ∀ t J, (∀ m < J, 2 < T^[m] (f t)) →
      ∀ i, T^[i] (T^[J] (f t)) ≤ (C + 2) * (T^[J] (f t) + 1) := by
    intro t J _
    exact AutoWFAccAux.excT hodd C (f t) (hx _ (hfR t)) J
  obtain ⟨Q, hQ3, hQle⟩ :=
    family_bound (C + 2) bN hbodd a β₀ hβ (e * l) (e * p) hep f hfam hlow' hB
  have hqy : ∀ m, m ≤ e * l + e * p * 1 → Drift2.q (f 1 : ℤ) 1 m = Drift2.q a bN m := by
    intro m hm
    rw [← Drift2.q_mul (bN : ℤ) hbz (f 1) m, hfam 1]
    exact Drift2.q_agree _ hbz _ _ _ _ hm
  rw [hf1] at hqy
  have hm : e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)) ≤ e * l + e * p * 1 := by
    have h1 : (Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1) ≤ l := by omega
    have h2 := Nat.mul_le_mul_left e h1
    omega
  rw [hqy _ hm]
  calc 3 ^ Drift2.q a bN (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)))
      ≤ 3 ^ Q := Nat.pow_le_pow_right (by norm_num) (hQle _)
    _ ≤ bN := hQ3
    _ < (2 ^ e) ^ p := by omega
    _ ≤ (2 ^ e) ^ Fintype.card τ := Nat.pow_le_pow_right (by omega) hpc

/-- Bound on the orbit of a long element (a copy of `long_orbit`, with only `key` replaced by `key_acc`). -/
theorem l3c_long_orbit_acc {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (C x : ℕ) (hx : ∀ z, R z x → l3c_PD D C z) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    ∀ m, T^[m] y ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) + KM := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hkey := l3c_key_acc he hN hodd C x hx y hy hlen
  obtain ⟨L0, hL0⟩ : ∃ L0, e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)) = L0 :=
    ⟨_, rfl⟩
  rw [hL0] at hkey
  obtain ⟨Q, hQ⟩ : ∃ Q, Drift2.q (y : ℤ) 1 L0 = Q := ⟨_, rfl⟩
  rw [hQ] at hkey
  have hm_le : ∀ m, m ≤ L0 → 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := by
    intro m hm
    have hid := Drift2.identity (y : ℤ) 1 (by norm_num) m
    rw [Drift2.num_nat] at hid
    have hS := Drift2.S_le (y : ℤ) 1 m
    have h3 : 3 ^ Drift2.q (y : ℤ) 1 m ≤ 3 ^ Q := by
      rw [← hQ]; exact Nat.pow_le_pow_right (by norm_num) (Drift2.q_mono _ _ hm)
    have heq : 2 ^ m * T^[m] y = 3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m := by
      have : ((2 ^ m * T^[m] y : ℕ) : ℤ) =
          ((3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    rw [heq]
    calc 3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m
        ≤ 3 ^ Drift2.q (y : ℤ) 1 m * y + 3 ^ Drift2.q (y : ℤ) 1 m * 2 ^ m := by omega
      _ = 3 ^ Drift2.q (y : ℤ) 1 m * (y + 2 ^ m) := by ring
      _ ≤ 3 ^ Q * (y + 2 ^ m) := Nat.mul_le_mul_right _ h3
  intro m
  by_cases hm : m ≤ L0
  · have h1 := hm_le m hm
    have h2 : y + 2 ^ m ≤ 2 ^ m * (y + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      nlinarith
    have h3 : 2 ^ m * T^[m] y ≤ 2 ^ m * (3 ^ Q * (y + 1)) := by
      calc 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := h1
        _ ≤ 3 ^ Q * (2 ^ m * (y + 1)) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ m * (3 ^ Q * (y + 1)) := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
    have h5 : 3 ^ Q * (y + 1) ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    omega
  · have h1 := hm_le L0 le_rfl
    have hy_lt : y < 2 ^ L0 * (2 ^ e) ^ (Fintype.card τ + 1) := by
      have h := Nat.lt_base_pow_length_digits (b := 2 ^ e) (m := y) (by omega)
      have : (2 ^ e) ^ (Nat.digits (2 ^ e) y).length = 2 ^ L0 * (2 ^ e) ^ (Fintype.card τ + 1) := by
        rw [← hL0, pow_mul, ← pow_add]; congr 1; omega
      omega
    have h2 : 3 ^ Q * (y + 2 ^ L0) < 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) := by
      have : y + 2 ^ L0 < 2 ^ L0 * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) := by
        rw [mul_add, mul_one]; omega
      calc 3 ^ Q * (y + 2 ^ L0) < 3 ^ Q * (2 ^ L0 * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) :=
            Nat.mul_lt_mul_of_pos_left this (by positivity)
        _ = 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) := by ring
    have h3 : T^[L0] y < 3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
    have h4 : 3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) ≤
        (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    have := hKM (T^[L0] y) (by omega) (m - L0)
    rw [← Function.iterate_add_apply, show m - L0 + L0 = m by omega] at this
    omega

/-- **`l3c_exc_step_acc`** (a copy of `exc_step` adapted to `S`-points): if the excursions of all elements of the lower set of `x ∈ D` are
at most `C* = 2 k^(2|τ|+2) + K_M`, then the excursion of `x` is at most `C*`. Lengths are examined only at `S`-points, and between `S`-points
the bound is `bound_from_gap` (the form (S2)). -/
theorem l3c_exc_step_acc {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hseg : SegD D R) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (x : ℕ) (hxD : x ∈ D)
    (hx : ∀ z, R z x → l3c_PD D (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) z) :
    ∀ i, T^[i] x ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1) := by
  classical
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hshort : ∀ j, (Nat.digits (2 ^ e) (T^[j] x)).length ≤
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 →
      T^[j] x < (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) := by
    intro j hj
    exact lt_of_len_le hk (by omega)
  have hkx : 2 ^ e * x + 1 ≤ 2 ^ e * (x + 1) := by nlinarith
  have hkpow : (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) ≤
      (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
    have h2 : (2 ^ e) ^ (Fintype.card τ + 1) * 2 ^ e ≤ (2 ^ e) ^ (2 * Fintype.card τ + 2) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1)
        ≤ (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * (x + 1)) := Nat.mul_le_mul_left _ hkx
      _ = ((2 ^ e) ^ (Fintype.card τ + 1) * 2 ^ e) * (x + 1) := by ring
      _ ≤ (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := Nat.mul_le_mul_right _ h2
  have hKMx : KM ≤ KM * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hc : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.mpr ⟨N.start⟩
  intro i
  by_cases hex : ∃ j, j ≤ i ∧ T^[j] x ∈ D ∧
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 < (Nat.digits (2 ^ e) (T^[j] x)).length
  · obtain ⟨hj0i, hj0D, hj0long⟩ := Nat.find_spec hex
    obtain ⟨j0, hj0⟩ : ∃ j0, Nat.find hex = j0 := ⟨_, rfl⟩
    rw [hj0] at hj0i hj0D hj0long
    have hmin : ∀ j < j0, T^[j] x ∈ D → (Nat.digits (2 ^ e) (T^[j] x)).length ≤
        (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 := by
      intro j hj hjD
      have := Nat.find_min hex (hj0 ▸ hj)
      by_contra hcon
      exact this ⟨by omega, hjD, by omega⟩
    have hj0pos : 1 ≤ j0 := by
      by_contra h
      have h0 : j0 = 0 := by omega
      rw [h0, Function.iterate_zero_apply] at hj0long
      omega
    have hlong3 : 3 ≤ (Nat.digits (2 ^ e) (T^[j0] x)).length := by omega
    have hgt3 : 2 < T^[j0] x := by
      have hne : T^[j0] x ≠ 0 := by
        intro h0; rw [h0] at hlong3; simp at hlong3
      have h1 := Nat.base_pow_length_digits_le (2 ^ e) (T^[j0] x) (by omega) hne
      have h2 : (2 ^ e) ^ 3 ≤ (2 ^ e) ^ (Nat.digits (2 ^ e) (T^[j0] x)).length :=
        Nat.pow_le_pow_right (by omega) hlong3
      have h3 : (2 ^ e) ^ 3 = 2 ^ e * (2 ^ e * 2 ^ e) := by ring
      have h4 : 4 ≤ 2 ^ e * 2 ^ e := by nlinarith
      have h5 : 2 ^ e * (2 ^ e * 2 ^ e) ≤ 2 ^ e * T^[j0] x := by omega
      have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
      omega
    have hrel : R (T^[j0] x) x := hseg x j0 hxD hj0pos hj0D hgt3
    -- The preceding `S`-point is short
    obtain ⟨s, hs, hsD, hgap⟩ := lastD x (j0 - 1) hxD
    have hstep : T^[j0] x ≤ 2 * T^[s] x + 1 :=
      bound_from_gap hodd x s j0 (by omega) (fun m h1 h2 => hgap m h1 (by omega))
    have hprev := hshort s (hmin s (by omega) hsD)
    have hlo := l3c_long_orbit_acc he hN hodd _ x hx KM hKM (T^[j0] x) hrel
      (by omega) (i - j0)
    rw [← Function.iterate_add_apply, show i - j0 + j0 = i by omega] at hlo
    have hy1 : T^[j0] x + 1 ≤ 2 * ((2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1)) := by omega
    have hfin : (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) ≤
        2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
      calc (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1)
          ≤ (2 ^ e) ^ Fintype.card τ * (2 * ((2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1))) :=
            Nat.mul_le_mul_left _ hy1
        _ = 2 * ((2 ^ e) ^ (2 * Fintype.card τ + 1) * (2 ^ e * x + 1)) := by ring
        _ ≤ 2 * ((2 ^ e) ^ (2 * Fintype.card τ + 1) * (2 ^ e * (x + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkx)
        _ = 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by ring
    calc T^[i] x ≤ (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) + KM := hlo
      _ ≤ 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) + KM * (x + 1) := by omega
      _ = (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1) := by ring
  · -- No long `S`-point at time `i` or earlier: from the last `S`-point, by the form (S2)
    obtain ⟨s, hs, hsD, hgap⟩ := lastD x i hxD
    have h0 : T^[i] x ≤ 2 * T^[s] x + 1 :=
      bound_from_gap hodd x s i hs (fun m h1 h2 => hgap m h1 (by omega))
    have h1 := hshort s (by
      by_contra hcon
      exact hex ⟨s, hs, hsD, by omega⟩)
    have h2 : 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) ≤
        (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * ((2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1)) ≤
        2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ hkpow
    omega

/-- **The core for base `2^e`** (the form restricted to `R ⊆ D × D`). The induction predicate is `x ∈ D → l3c_PD D C x`: for `s = 0`, `l3c_exc_step_acc`;
for `s ≥ 1`, (Seg$_D$′) gives `T^s x ≺ x`, so the induction hypothesis applies. -/
theorem l3c_core_pow2 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (hwf : WellFounded R)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hseg : SegD D R) : False := by
  have hbdd := AutoWFAccAux.orbit_bdd_of_hits (l3c_orbit_hits hodd hwf hseg)
  obtain ⟨KM, hKM⟩ := AutoWF2eX0.orbit_bdd_upto_of hbdd
    ((2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1))
  have hall : ∀ x, x ∈ D → l3c_PD D (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) x := by
    intro x
    refine WellFounded.induction hwf
      (C := fun x => x ∈ D → l3c_PD D (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) x) x ?_
    intro x ih hxD s hsD hs2
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · subst h0
      exact l3c_exc_step_acc he hN hodd hseg KM hKM x hxD
        (fun z hz => ih z hz (hRD z x hz).1)
    · exact ih _ (hseg x s hxD hpos hsD hs2) hsD 0 hsD hs2
  generalize hCs : 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM = Cs at hall
  obtain ⟨a, ha, hbig⟩ := exists_three_pow_gt Cs
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h4 : 4 ≤ 2 ^ a := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hmD : 2 ^ a - 1 ∈ D := by
    apply hodd
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h := hall (2 ^ a - 1) hmD 0 hmD (by show 2 < 2 ^ a - 1; omega) a
  simp only [Function.iterate_zero, id_eq] at h
  rw [T_iter_mersenne a a le_rfl] at h
  rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_add_cancel h1] at h
  omega

end accSeg

section accSegNP

open AutoWFAccAux

variable {D : Set ℕ}

/-- For `z ∈ D` with finite lower set, the excursion is at most `2 k^|τ| k + 2` (the `S`-points above 2 are
`≺ z` by the chain, so their numbers of digits are bounded, and between `S`-points the form (S2) applies). -/
lemma l3c_exc_of_fin_acc {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hseg : SegD D R)
    {z : ℕ} (hzD : z ∈ D) (hfin : {y | R y z}.Finite) :
    ∀ i, T^[i] z ≤ (2 * k ^ Fintype.card τ * k + 2) * (z + 1) := by
  intro i
  obtain ⟨s, hs, hsD, hgap⟩ := lastD z i hzD
  have h0 : T^[i] z ≤ 2 * T^[s] z + 1 :=
    bound_from_gap hodd z s i hs (fun m h1 h2 => hgap m h1 (by omega))
  have hkc : 1 ≤ k ^ Fintype.card τ := Nat.one_le_pow _ _ (by omega)
  have hv : T^[s] z ≤ k ^ Fintype.card τ * (k * z + 1) ∨ T^[i] z ≤ 2 := by
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · left
      subst hs0
      simp only [Function.iterate_zero, id_eq]
      have : z ≤ k * z + 1 := by nlinarith
      calc z ≤ k * z + 1 := this
        _ ≤ k ^ Fintype.card τ * (k * z + 1) := Nat.le_mul_of_pos_left _ hkc
    · by_cases h2 : T^[s] z ≤ 2
      · right
        have := iter_small _ h2 (i - s)
        rwa [← Function.iterate_add_apply, show i - s + s = i by omega] at this
      · left
        have hrel := hseg z s hzD hspos hsD (by omega)
        exact (lt_of_len_le hk (len_le_of_rel_fin hk hN hfin hrel)).le
  rcases hv with hv | hv
  · have h1 : 2 * (k ^ Fintype.card τ * (k * z + 1)) + 1 ≤
        (2 * k ^ Fintype.card τ * k + 2) * (z + 1) := by
      have : k ^ Fintype.card τ ≤ k ^ Fintype.card τ * k := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    omega
  · have : 2 ≤ (2 * k ^ Fintype.card τ * k + 2) * (z + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    omega

/-- If every lower set is finite, contradiction (the climb of `2^a - 1`; replaces `lemmaB_order`). -/
lemma l3c_contra_allfin {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hseg : SegD D R)
    (hG : ∀ x, {y | R y x}.Finite) : False := by
  obtain ⟨a, ha, hbig⟩ := exists_three_pow_gt (2 * k ^ Fintype.card τ * k + 2)
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hmD : 2 ^ a - 1 ∈ D := by
    apply hodd
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h := l3c_exc_of_fin_acc hk hN hodd hseg hmD (hG _) a
  rw [T_iter_mersenne a a le_rfl] at h
  rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_add_cancel h1] at h
  omega

/-- **The core for odd bases** (a copy of `autoWF_odd`, in the form restricted to `R ⊆ D × D`). -/
theorem l3c_core_odd {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hoddk : k % 2 = 1)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (hwf : WellFounded R)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hseg : SegD D R) : False := by
  have hk : 2 ≤ k := by omega
  by_cases hG : ∀ x, {y | R y x}.Finite
  · exact l3c_contra_allfin hk hN hodd hseg hG
  · push Not at hG
    obtain ⟨x0, hx0G, hmin⟩ := hwf.has_min {x | ¬ {y | R y x}.Finite} hG
    have hbelow : ∀ y, R y x0 → {w | R w y}.Finite := by
      intro y hy
      by_contra h
      exact hmin y h hy
    have hinf : {y | R y x0}.Infinite := hx0G
    -- A lower element with many digits
    obtain ⟨y, hy, hybig⟩ :=
      hinf.exists_gt (k ^ ((Nat.digits k x0).length + Fintype.card τ))
    have hylen : (Nat.digits k x0).length + Fintype.card τ < (Nat.digits k y).length := by
      by_contra h
      push Not at h
      have h1 := Nat.lt_base_pow_length_digits (b := k) (m := y) (by omega)
      have h2 := Nat.pow_le_pow_right (n := k) (by omega) h
      omega
    -- Pumping with the value formula (the machine checks `D × D`, so the family stays in `D`)
    obtain ⟨f, β, p, hβ, hp, hf, hrec⟩ := pump_pad_val hk N ((hN y x0).mpr hy) hylen
    have hfR : ∀ t, R (f t) x0 := fun t => (hN (f t) x0).mp (hf t)
    -- Restrict to even t: f (2 s) = f 0 + γ gs u s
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
      have hkp : k ^ p % 2 = 1 := by rw [Nat.pow_mod, hoddk]; simp
      obtain ⟨j, hj⟩ : ∃ j, k ^ p = 2 * j + 1 := ⟨k ^ p / 2, by omega⟩
      have : u = 4 * (j * j + j) + 1 := by rw [hu, pow_mul', hj]; ring
      omega
    -- γ = 2^ρ γ'
    have hγ0 : γ ≠ 0 := by
      rw [hγ]; exact Nat.mul_ne_zero (by omega) (by positivity)
    obtain ⟨ρ, γ', hγ'odd, hγeq⟩ := Nat.exists_eq_two_pow_mul_odd hγ0
    have hγ'1 : γ' % 2 = 1 := Nat.odd_iff.mp hγ'odd
    obtain ⟨e, he⟩ := T_iter_add ρ (f 0)
    -- The length K of the climb
    set C0 := 2 * k ^ Fintype.card τ * k + 2 with hC0
    obtain ⟨K, hK2, hKbig⟩ := exists_three_pow_gt (C0 * 2 ^ ρ)
    -- By the 2-adic covering, a point that becomes -1 mod 2^K after ρ steps
    have ha : (3 ^ e * γ') % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hγ'1]; simp
    obtain ⟨s, -, q, hq⟩ := cover u hu4 (3 ^ e * γ') (T^[ρ] (f 0) + 1) ha K 0
    set z := f (2 * s) with hzdef
    have hzR : R z x0 := hfR _
    have hzfin := hbelow z hzR
    have hzD : z ∈ D := (hRD z x0 hzR).1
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
    -- Upper bound on the excursion of `z` with finite lower set
    have hval := l3c_exc_of_fin_acc hk hN hodd hseg hzD hzfin (K + ρ)
    rw [hTK, ← hC0] at hval
    have hzle := le_two_pow_T_iter ρ z
    have hz1 : z + 1 ≤ 2 ^ ρ * (2 ^ K * q) := by
      have h1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
      calc z + 1 ≤ 2 ^ ρ * T^[ρ] z + 2 ^ ρ := by omega
        _ = 2 ^ ρ * (T^[ρ] z + 1) := by ring
        _ = 2 ^ ρ * (2 ^ K * q) := by rw [hm]
    have hb1 : C0 * (z + 1) ≤ C0 * 2 ^ ρ * 2 ^ K * q := by
      calc C0 * (z + 1) ≤ C0 * (2 ^ ρ * (2 ^ K * q)) := Nat.mul_le_mul_left _ hz1
        _ = C0 * 2 ^ ρ * 2 ^ K * q := by ring
    have hb2 : C0 * 2 ^ ρ * 2 ^ K * q < (3 ^ K - 1) * q :=
      Nat.mul_lt_mul_of_pos_right hKbig (by omega)
    have hb3 : (3 ^ K - 1) * q = 3 ^ K * q - q := by rw [Nat.sub_mul, one_mul]
    omega

/-- **The core for even bases that are not powers of 2** (a copy of `autoWF_even`, in the form restricted to `R ⊆ D × D`). -/
theorem l3c_core_even {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0)
    (hnp : ¬ ∃ e, k = 2 ^ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (hwf : WellFounded R)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hseg : SegD D R) : False := by
  by_cases hG : ∀ x, {y | R y x}.Finite
  · exact l3c_contra_allfin hk hN hodd hseg hG
  · push Not at hG
    obtain ⟨x1, hx1⟩ := hG
    -- The $G'$ device: the lower sets of the points at good times of the lower elements are all finite
    obtain ⟨x0, hx0G, hbelow⟩ := l3c_min_G' hwf ⟨x1, 0, Or.inl rfl, hx1⟩
    have hinf : {y | R y x0}.Infinite := hx0G
    -- A lower element with many digits
    obtain ⟨y, hy, hybig⟩ :=
      hinf.exists_gt (k ^ ((Nat.digits k x0).length + Fintype.card τ))
    have hylen : (Nat.digits k x0).length + Fintype.card τ < (Nat.digits k y).length := by
      by_contra h
      push Not at h
      have h1 := Nat.lt_base_pow_length_digits (b := k) (m := y) (by omega)
      have h2 := Nat.pow_le_pow_right (n := k) (by omega) h
      omega
    -- Pumping with the value formula
    obtain ⟨f, β, p, hβ, hp, hf, hrec⟩ := pump_pad_val hk N ((hN y x0).mpr hy) hylen
    have hfR : ∀ t, R (f t) x0 := fun t => (hN (f t) x0).mp (hf t)
    set c := Fintype.card τ with hc
    -- The excursion at every point of the `T`-orbit of a family point is at most `(2 k^c k + 2) + 2` (the observation of step 3)
    have hB : ∀ t J, (∀ m < J, 2 < T^[m] (f (t + 1))) →
        ∀ i, T^[i] (T^[J] (f (t + 1))) ≤
          ((2 * k ^ c * k + 2) + 2) * (T^[J] (f (t + 1)) + 1) := by
      intro t J _
      have hfD := (hRD _ _ (hfR (t + 1))).1
      refine AutoWFAccAux.excT hodd (2 * k ^ c * k + 2) (f (t + 1)) ?_ J
      intro s hsD hs2
      apply l3c_exc_of_fin_acc hk hN hodd hseg hsD
      rcases Nat.eq_zero_or_pos s with h0 | hpos
      · exact hbelow _ (hfR (t + 1)) s (Or.inl h0)
      · exact hbelow _ (hfR (t + 1)) s (Or.inr (hseg _ s hfD hpos hsD hs2))
    -- Factor the base as k = 2^a k'
    obtain ⟨ea, k', hk'odd, hkeq⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
    have hk'1 : k' % 2 = 1 := Nat.odd_iff.mp hk'odd
    have hea : 1 ≤ ea := by
      by_contra h0
      have : ea = 0 := by omega
      rw [this, pow_zero, one_mul] at hkeq
      omega
    have hk'3 : 3 ≤ k' := by
      by_contra hlt
      have : k' = 1 := by omega
      exact hnp ⟨ea, by rw [hkeq, this, mul_one]⟩
    -- b = k^p - 1 is odd
    have hkp2 : 2 ≤ k ^ p := by
      calc 2 ≤ k := hk
        _ = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ p := Nat.pow_le_pow_right (by omega) hp
    have hkpev : k ^ p % 2 = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
      rw [hj, pow_succ, Nat.mul_mod, hev]; simp
    obtain ⟨b, hb⟩ : ∃ b, k ^ p - 1 = b := ⟨_, rfl⟩
    have hbodd : b % 2 = 1 := by omega
    have hbz : (b : ℤ) = (k : ℤ) ^ p - 1 := by
      rw [← hb]; push_cast [show 1 ≤ k ^ p by omega]; ring
    -- The linear formula for the values: b f t = b f 0 + β (k^(p t) - 1)
    have hlin : ∀ t, (b : ℤ) * (f t : ℤ) = b * f 0 + β * ((k : ℤ) ^ (p * t) - 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [hrec]
        push_cast
        rw [mul_add, ih, hbz, show p * (t + 1) = p * t + p by ring, pow_add]
        ring
    set h := ea * p with hh
    have hh1 : 1 ≤ h := Nat.mul_pos hea hp
    set w := k' ^ p with hw
    have hw3 : 3 ≤ w := by
      calc 3 ≤ k' := hk'3
        _ = k' ^ 1 := (pow_one k').symm
        _ ≤ k' ^ p := Nat.pow_le_pow_right (by omega) hp
    have hwodd : w % 2 = 1 := by rw [hw, Nat.pow_mod, hk'1]; simp
    have hkpow : ∀ n, (k : ℤ) ^ (p * n) = 2 ^ (h * n) * (w : ℤ) ^ n := by
      intro n
      rw [hkeq, hh, hw]
      push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]
    have hfam : ∀ t, (b : ℤ) * (f (t + 1) : ℤ) =
        ((b : ℤ) * f 0 - β) + 2 ^ (h * t) * (((β * 2 ^ h * w : ℕ) : ℤ) * (w : ℤ) ^ t) := by
      intro t
      rw [hlin, hkpow]
      push_cast
      rw [show h * (t + 1) = h * t + h by ring, pow_add, pow_succ]
      ring
    have hlow : ∀ t, 2 ^ (h * t) ≤ f (t + 1) := by
      intro t
      rw [hrec]
      have h1 : k ^ (p * t) = 2 ^ (h * t) * w ^ t := by
        have := hkpow t
        exact_mod_cast this
      have h2 : 1 ≤ w ^ t := Nat.one_le_pow _ _ (by omega)
      have h3 : 2 ^ (h * t) ≤ k ^ (p * t) := by rw [h1]; exact Nat.le_mul_of_pos_right _ h2
      have h4 : k ^ (p * t) ≤ β * k ^ (p * t) := Nat.le_mul_of_pos_left _ hβ
      omega
    exact AutoWFEven.family_even ((2 * k ^ c * k + 2) + 2) b hbodd ((b : ℤ) * f 0 - β)
      (β * 2 ^ h * w) w (by positivity) hw3 hwodd h hh1 (fun t => f (t + 1)) hfam hlow hB

end accSegNP

/-! ## The (Ch$_{r,B}$) form of `thm:window` -/

section window

open AutoWFWindowAux

variable {R : ℕ → ℕ → Prop} {B r : ℕ}

/-- The induction predicate: the excursion at the points at good times is at most `C`. -/
def l3c_PW (R : ℕ → ℕ → Prop) (C z : ℕ) : Prop :=
  ∀ s, (s = 0 ∨ R (T^[s] z) z) → ∀ i, T^[i] (T^[s] z) ≤ C * (T^[s] z + 1)


/-- **Transferring the excursion**: if the excursion of `z` at good times is at most `C`, then it is at most `C 2^r + K'` at every point of the orbit of `z`. -/
lemma l3c_excW (hch : Ch R B r)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K') (C z : ℕ)
    (h : ∀ s, (s = 0 ∨ R (T^[s] z) z) → ∀ i, T^[i] (T^[s] z) ≤ C * (T^[s] z + 1)) :
    ∀ J i, T^[i] (T^[J] z) ≤ (C * 2 ^ r + K') * (T^[J] z + 1) := by
  intro J i
  by_cases hd : ∃ m, m ≤ J ∧ T^[m] z ≤ B
  · obtain ⟨m, hmJ, hmB⟩ := hd
    have h1 := hK' _ hmB (i + (J - m))
    rw [Function.iterate_add_apply, ← Function.iterate_add_apply T (J - m) m z,
      show J - m + m = J by omega] at h1
    have h2 : K' ≤ (C * 2 ^ r + K') * (T^[J] z + 1) :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  · push Not at hd
    obtain ⟨s, hsJ, hJs, hg⟩ := hch z J (fun m hm => hd m hm)
    have h1 := h s hg (i + (J - s))
    rw [Function.iterate_add_apply, ← Function.iterate_add_apply T (J - s) s z,
      show J - s + s = J by omega] at h1
    have h2 := le_two_pow_T_iter (J - s) (T^[s] z)
    rw [← Function.iterate_add_apply, show J - s + s = J by omega] at h2
    have h3 : 2 ^ (J - s) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : T^[s] z + 1 ≤ 2 ^ r * (T^[J] z + 1) := by
      have h5 : 2 ^ (J - s) * T^[J] z ≤ 2 ^ r * T^[J] z := Nat.mul_le_mul_right _ h3
      have h6 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have h7 : 2 ^ r * (T^[J] z + 1) = 2 ^ r * T^[J] z + 2 ^ r := by ring
      omega
    calc T^[i] (T^[J] z) ≤ C * (T^[s] z + 1) := h1
      _ ≤ C * (2 ^ r * (T^[J] z + 1)) := Nat.mul_le_mul_left _ h4
      _ = (C * 2 ^ r) * (T^[J] z + 1) := by ring
      _ ≤ (C * 2 ^ r + K') * (T^[J] z + 1) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-! ### Base `2^e`: `l3c_key_W`, the orbit of a long element (`l3c_long_orbit_W`), `l3c_exc_step_W` -/

/-- **`l3c_key_W`** (a copy of `AutoWFAccAux.key_acc`; only the source of the bound `hB` on the excursion of the family orbits changes: `excW`). -/
theorem l3c_key_W {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (hch : Ch R B r)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K')
    (C x : ℕ) (hx : ∀ z, R z x → l3c_PW R C z) (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    3 ^ Drift2.q (y : ℤ) 1 (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1))) <
      (2 ^ e) ^ Fintype.card τ := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  obtain ⟨f, l, p, P, Bv, Cv, hp1, hpc, hl, hCv, hacc, hf1, hval, hlow⟩ :=
    pump_top_val hk N ((hN y x).mpr hy) hlen
  have hfR : ∀ t, R (f t) x := fun t => (hN (f t) x).mp (hacc t)
  have hpow : ∀ n, (2 ^ e) ^ n = 2 ^ (e * n) := fun n => by rw [← pow_mul]
  have hep : 1 ≤ e * p := Nat.mul_pos he hp1
  have hkp : 2 ≤ (2 ^ e) ^ p := by
    rw [hpow]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (e * p) := Nat.pow_le_pow_right (by norm_num) hep
  obtain ⟨bN, hbN⟩ : ∃ bN, (2 ^ e) ^ p - 1 = bN := ⟨_, rfl⟩
  rw [hbN] at hval
  have hbN1 : bN + 1 = (2 ^ e) ^ p := by omega
  have hbodd : bN % 2 = 1 := by
    have : (2 ^ e) ^ p % 2 = 0 := by
      rw [hpow]
      obtain ⟨j, hj⟩ : ∃ j, e * p = j + 1 := ⟨e * p - 1, by omega⟩
      rw [hj, pow_succ]; simp
    omega
  have hbz : (bN : ℤ) % 2 = 1 := by omega
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, Bv + bN * Cv = β₀ := ⟨_, rfl⟩
  rw [hβ₀] at hval
  have hβ : 0 < β₀ := by
    rw [← hβ₀]
    have : 1 ≤ bN := by omega
    have : 1 ≤ bN * Cv := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  set a : ℤ := (bN : ℤ) * P - 2 ^ (e * l) * Bv with ha
  have hfam : ∀ t, (bN : ℤ) * (f t : ℤ) = a + 2 ^ (e * l + e * p * t) * (β₀ : ℤ) := by
    intro t
    have h1 := hval t
    rw [hpow, hpow] at h1
    have h2 : ((bN * f t + 2 ^ (e * l) * Bv : ℕ) : ℤ) =
        ((bN * P + 2 ^ (e * (l + p * t)) * β₀ : ℕ) : ℤ) := by rw [h1]
    push_cast at h2
    rw [ha, show e * l + e * p * t = e * (l + p * t) by ring]
    linarith
  have hlow' : ∀ t, 2 ^ (e * l + e * p * t) ≤ f t := by
    intro t
    have := hlow t
    rwa [hpow, show e * (l + p * t) = e * l + e * p * t by ring] at this
  -- The excursion is at most `C 2^r + K'` at every point of the orbit of a family point (`excW`)
  have hB : ∀ t J, (∀ m < J, 2 < T^[m] (f t)) →
      ∀ i, T^[i] (T^[J] (f t)) ≤ (C * 2 ^ r + K') * (T^[J] (f t) + 1) := by
    intro t J _
    exact l3c_excW hch K' hK' C (f t) (hx _ (hfR t)) J
  obtain ⟨Q, hQ3, hQle⟩ :=
    family_bound (C * 2 ^ r + K') bN hbodd a β₀ hβ (e * l) (e * p) hep f hfam hlow' hB
  have hqy : ∀ m, m ≤ e * l + e * p * 1 → Drift2.q (f 1 : ℤ) 1 m = Drift2.q a bN m := by
    intro m hm
    rw [← Drift2.q_mul (bN : ℤ) hbz (f 1) m, hfam 1]
    exact Drift2.q_agree _ hbz _ _ _ _ hm
  rw [hf1] at hqy
  have hm : e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)) ≤ e * l + e * p * 1 := by
    have h1 : (Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1) ≤ l := by omega
    have h2 := Nat.mul_le_mul_left e h1
    omega
  rw [hqy _ hm]
  calc 3 ^ Drift2.q a bN (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)))
      ≤ 3 ^ Q := Nat.pow_le_pow_right (by norm_num) (hQle _)
    _ ≤ bN := hQ3
    _ < (2 ^ e) ^ p := by omega
    _ ≤ (2 ^ e) ^ Fintype.card τ := Nat.pow_le_pow_right (by omega) hpc

/-- Bound on the orbit of a long element (a copy of `AutoWFAccAux.long_orbit_acc`, with only `key_acc` replaced by `key_W`). -/
theorem l3c_long_orbit_W {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (hch : Ch R B r)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K')
    (C x : ℕ) (hx : ∀ z, R z x → l3c_PW R C z) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    ∀ m, T^[m] y ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) + KM := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hkey := l3c_key_W he hN hch K' hK' C x hx y hy hlen
  obtain ⟨L0, hL0⟩ : ∃ L0, e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)) = L0 :=
    ⟨_, rfl⟩
  rw [hL0] at hkey
  obtain ⟨Q, hQ⟩ : ∃ Q, Drift2.q (y : ℤ) 1 L0 = Q := ⟨_, rfl⟩
  rw [hQ] at hkey
  have hm_le : ∀ m, m ≤ L0 → 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := by
    intro m hm
    have hid := Drift2.identity (y : ℤ) 1 (by norm_num) m
    rw [Drift2.num_nat] at hid
    have hS := Drift2.S_le (y : ℤ) 1 m
    have h3 : 3 ^ Drift2.q (y : ℤ) 1 m ≤ 3 ^ Q := by
      rw [← hQ]; exact Nat.pow_le_pow_right (by norm_num) (Drift2.q_mono _ _ hm)
    have heq : 2 ^ m * T^[m] y = 3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m := by
      have : ((2 ^ m * T^[m] y : ℕ) : ℤ) =
          ((3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    rw [heq]
    calc 3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m
        ≤ 3 ^ Drift2.q (y : ℤ) 1 m * y + 3 ^ Drift2.q (y : ℤ) 1 m * 2 ^ m := by omega
      _ = 3 ^ Drift2.q (y : ℤ) 1 m * (y + 2 ^ m) := by ring
      _ ≤ 3 ^ Q * (y + 2 ^ m) := Nat.mul_le_mul_right _ h3
  intro m
  by_cases hm : m ≤ L0
  · have h1 := hm_le m hm
    have h2 : y + 2 ^ m ≤ 2 ^ m * (y + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      nlinarith
    have h3 : 2 ^ m * T^[m] y ≤ 2 ^ m * (3 ^ Q * (y + 1)) := by
      calc 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := h1
        _ ≤ 3 ^ Q * (2 ^ m * (y + 1)) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ m * (3 ^ Q * (y + 1)) := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
    have h5 : 3 ^ Q * (y + 1) ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    omega
  · have h1 := hm_le L0 le_rfl
    have hy_lt : y < 2 ^ L0 * (2 ^ e) ^ (Fintype.card τ + 1) := by
      have h := Nat.lt_base_pow_length_digits (b := 2 ^ e) (m := y) (by omega)
      have : (2 ^ e) ^ (Nat.digits (2 ^ e) y).length = 2 ^ L0 * (2 ^ e) ^ (Fintype.card τ + 1) := by
        rw [← hL0, pow_mul, ← pow_add]; congr 1; omega
      omega
    have h2 : 3 ^ Q * (y + 2 ^ L0) < 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) := by
      have : y + 2 ^ L0 < 2 ^ L0 * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) := by
        rw [mul_add, mul_one]; omega
      calc 3 ^ Q * (y + 2 ^ L0) < 3 ^ Q * (2 ^ L0 * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) :=
            Nat.mul_lt_mul_of_pos_left this (by positivity)
        _ = 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) := by ring
    have h3 : T^[L0] y < 3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
    have h4 : 3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) ≤
        (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    have := hKM (T^[L0] y) (by omega) (m - L0)
    rw [← Function.iterate_add_apply, show m - L0 + L0 = m by omega] at this
    omega

/-- **EXC** (a copy of `AutoWFAccAux.exc_step_acc`, adapted to good times and the threshold `B`): if the excursions of the elements of the lower set of `x` are
all at most `C* = 2^r k^(2|τ|+2) + K_M + K'`, then the excursion of `x` is at most `C*`. -/
theorem l3c_exc_step_W {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (hch : Ch R B r)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K') (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (x : ℕ)
    (hx : ∀ z, R z x → l3c_PW R (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') z) :
    ∀ i, T^[i] x ≤ (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) := by
  classical
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hshort : ∀ j, (Nat.digits (2 ^ e) (T^[j] x)).length ≤
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 →
      T^[j] x < (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) := by
    intro j hj
    exact lt_of_len_le hk (by omega)
  have hkx : 2 ^ e * x + 1 ≤ 2 ^ e * (x + 1) := by nlinarith
  have hkpow : (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) ≤
      (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
    have h2 : (2 ^ e) ^ (Fintype.card τ + 1) * 2 ^ e ≤ (2 ^ e) ^ (2 * Fintype.card τ + 2) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1)
        ≤ (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * (x + 1)) := Nat.mul_le_mul_left _ hkx
      _ = ((2 ^ e) ^ (Fintype.card τ + 1) * 2 ^ e) * (x + 1) := by ring
      _ ≤ (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := Nat.mul_le_mul_right _ h2
  have hKMx : KM ≤ KM * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hK'x : K' ≤ K' * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
  intro i
  -- If the orbit drops to `B` or below by time `i`, the later values are at most `K'`
  by_cases hsm : ∃ m, m ≤ i ∧ T^[m] x ≤ B
  · obtain ⟨m, hmi, hmB⟩ := hsm
    have h1 := hK' _ hmB (i - m)
    rw [← Function.iterate_add_apply, show i - m + m = i by omega] at h1
    have h2 : K' * (x + 1) ≤ (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  push Not at hsm
  by_cases hex : ∃ j, j ≤ i ∧ 1 ≤ j ∧ R (T^[j] x) x ∧
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 < (Nat.digits (2 ^ e) (T^[j] x)).length
  · obtain ⟨hj0i, hj01, hj0R, hj0long⟩ := Nat.find_spec hex
    obtain ⟨j0, hj0⟩ : ∃ j0, Nat.find hex = j0 := ⟨_, rfl⟩
    rw [hj0] at hj0i hj01 hj0R hj0long
    have hmin : ∀ j < j0, 1 ≤ j → R (T^[j] x) x → (Nat.digits (2 ^ e) (T^[j] x)).length ≤
        (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 := by
      intro j hj hj1 hjR
      have := Nat.find_min hex (hj0 ▸ hj)
      by_contra hcon
      exact this ⟨by omega, hj1, hjR, by omega⟩
    -- The preceding good time is short
    obtain ⟨s, hs, hjs, hg⟩ := hch x (j0 - 1) (fun m hm => hsm m (by omega))
    have hsshort : (Nat.digits (2 ^ e) (T^[s] x)).length ≤
        (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 := by
      rcases Nat.eq_zero_or_pos s with h0 | hpos
      · subst h0; rw [Function.iterate_zero_apply]; omega
      · exact hmin s (by omega) hpos (hg.resolve_left (by omega))
    have hprev : T^[s] x + 1 ≤ (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) := hshort s hsshort
    have hstep : T^[j0] x + 1 ≤ 2 ^ r * (T^[s] x + 1) := by
      have := iter_le_pow (j0 - s) r (by omega) (T^[s] x)
      rwa [← Function.iterate_add_apply, show j0 - s + s = j0 by omega] at this
    have hlo := l3c_long_orbit_W he hN hch K' hK' _ x hx KM hKM (T^[j0] x) hj0R
      (by omega) (i - j0)
    rw [← Function.iterate_add_apply, show i - j0 + j0 = i by omega] at hlo
    have hfin : (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) ≤
        2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
      calc (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1)
          ≤ (2 ^ e) ^ Fintype.card τ *
              (2 ^ r * ((2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1))) :=
            Nat.mul_le_mul_left _ (le_trans hstep (Nat.mul_le_mul_left _ hprev))
        _ = 2 ^ r * ((2 ^ e) ^ (2 * Fintype.card τ + 1) * (2 ^ e * x + 1)) := by ring
        _ ≤ 2 ^ r * ((2 ^ e) ^ (2 * Fintype.card τ + 1) * (2 ^ e * (x + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkx)
        _ = 2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by ring
    calc T^[i] x ≤ (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) + KM := hlo
      _ ≤ 2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) + KM * (x + 1) := by omega
      _ ≤ (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) := by
          rw [add_mul, add_mul]; omega
  · -- No long good time at time `i` or earlier: from the preceding good time
    push Not at hex
    obtain ⟨s, hs, his, hg⟩ := hch x i hsm
    have hsshort : (Nat.digits (2 ^ e) (T^[s] x)).length ≤
        (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 := by
      rcases Nat.eq_zero_or_pos s with h0 | hpos
      · subst h0; rw [Function.iterate_zero_apply]; omega
      · exact hex s hs hpos (hg.resolve_left (by omega))
    have hprev : T^[s] x + 1 ≤ (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) := hshort s hsshort
    have hstep : T^[i] x + 1 ≤ 2 ^ r * (T^[s] x + 1) := by
      have := iter_le_pow (i - s) r (by omega) (T^[s] x)
      rwa [← Function.iterate_add_apply, show i - s + s = i by omega] at this
    have h3 : 2 ^ r * (T^[s] x + 1) ≤ 2 ^ r * ((2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1)) :=
      Nat.mul_le_mul_left _ (le_trans hprev hkpow)
    have h4 : 2 ^ r * ((2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1)) ≤
        (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- **The core for base `2^e`**. -/
theorem l3c_core_pow2_W {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (hwf : WellFounded R) (hch : Ch R B r) : False := by
  have hbdd := bdd_of_hits (B + 1) (orbit_hitsW hwf (win_of_ch hch))
  obtain ⟨KM, hKM⟩ := AutoWF2eX0.orbit_bdd_upto_of hbdd
    ((2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1))
  obtain ⟨K', hK'⟩ := AutoWF2eX0.orbit_bdd_upto_of hbdd B
  have hall : ∀ x, l3c_PW R (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') x := by
    intro x
    refine WellFounded.induction hwf
      (C := fun x => l3c_PW R (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') x) x ?_
    intro x ih s hg
    rcases hg with h0 | hR
    · subst h0
      exact l3c_exc_step_W he hN hch K' hK' KM hKM x ih
    · exact ih _ hR 0 (Or.inl rfl)
  generalize hCs : 2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K' = Cs at hall
  obtain ⟨a, -, hbig⟩ := exists_three_pow_gt Cs
  have h := hall (2 ^ a - 1) 0 (Or.inl rfl) a
  simp only [Function.iterate_zero, id_eq] at h
  rw [T_iter_mersenne a a le_rfl] at h
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_add_cancel h1] at h
  omega

/-! ### Odd bases, and even bases that are not powers of 2 -/

/-- For `z` with finite lower set, the excursion is at most `2^r k^|τ| k + K'` (the points at good
times are `≺ z`, so their numbers of digits are bounded, and between good times `iter_le_pow`). -/
lemma l3c_exc_of_fin_W {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (hch : Ch R B r)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K')
    {z : ℕ} (hfin : {y | R y z}.Finite) :
    ∀ i, T^[i] z ≤ (2 ^ r * k ^ Fintype.card τ * k + K') * (z + 1) := by
  intro i
  by_cases hd : ∃ m, m ≤ i ∧ T^[m] z ≤ B
  · obtain ⟨m, hmi, hmB⟩ := hd
    have h1 := hK' _ hmB (i - m)
    rw [← Function.iterate_add_apply, show i - m + m = i by omega] at h1
    have h2 : K' ≤ (2 ^ r * k ^ Fintype.card τ * k + K') * (z + 1) :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  · push Not at hd
    obtain ⟨s, hs, his, hg⟩ := hch z i hd
    have hkc : 1 ≤ k ^ Fintype.card τ := Nat.one_le_pow _ _ (by omega)
    have hv : T^[s] z + 1 ≤ k ^ Fintype.card τ * (k * z + 1) := by
      rcases hg with h0 | hg
      · subst h0
        rw [Function.iterate_zero_apply]
        have : z + 1 ≤ k * z + 1 := by nlinarith
        calc z + 1 ≤ k * z + 1 := this
          _ ≤ k ^ Fintype.card τ * (k * z + 1) := Nat.le_mul_of_pos_left _ hkc
      · have := lt_of_len_le hk (len_le_of_rel_fin hk hN hfin hg)
        omega
    have hstep : T^[i] z + 1 ≤ 2 ^ r * (T^[s] z + 1) := by
      have := iter_le_pow (i - s) r (by omega) (T^[s] z)
      rwa [← Function.iterate_add_apply, show i - s + s = i by omega] at this
    have h3 : 2 ^ r * (k ^ Fintype.card τ * (k * z + 1)) ≤
        2 ^ r * k ^ Fintype.card τ * k * (z + 1) := by
      have : k * z + 1 ≤ k * (z + 1) := by nlinarith
      calc 2 ^ r * (k ^ Fintype.card τ * (k * z + 1))
          ≤ 2 ^ r * (k ^ Fintype.card τ * (k * (z + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
        _ = 2 ^ r * k ^ Fintype.card τ * k * (z + 1) := by ring
    have h4 : 2 ^ r * (T^[s] z + 1) ≤ 2 ^ r * (k ^ Fintype.card τ * (k * z + 1)) :=
      Nat.mul_le_mul_left _ hv
    have h5 : 2 ^ r * k ^ Fintype.card τ * k * (z + 1) ≤
        (2 ^ r * k ^ Fintype.card τ * k + K') * (z + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    omega

/-- If every lower set is finite, contradiction (the climb of `2^a - 1`). -/
lemma l3c_contra_allfin_W {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (hch : Ch R B r)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K')
    (hG : ∀ x, {y | R y x}.Finite) : False := by
  obtain ⟨a, ha, hbig⟩ := exists_three_pow_gt (2 ^ r * k ^ Fintype.card τ * k + K')
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h := l3c_exc_of_fin_W hk hN hch K' hK' (hG (2 ^ a - 1)) a
  rw [T_iter_mersenne a a le_rfl] at h
  rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_add_cancel h1] at h
  omega

/-- **The core for odd bases** (a copy of `AutoWFAccAux.core_odd`). -/
theorem l3c_core_odd_W {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hoddk : k % 2 = 1)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (hwf : WellFounded R) (hch : Ch R B r)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K') : False := by
  have hk : 2 ≤ k := by omega
  by_cases hG : ∀ x, {y | R y x}.Finite
  · exact l3c_contra_allfin_W hk hN hch K' hK' hG
  · push Not at hG
    obtain ⟨x0, hx0G, hmin⟩ := hwf.has_min {x | ¬ {y | R y x}.Finite} hG
    have hbelow : ∀ y, R y x0 → {w | R w y}.Finite := by
      intro y hy
      by_contra h
      exact hmin y h hy
    have hinf : {y | R y x0}.Infinite := hx0G
    -- A lower element with many digits
    obtain ⟨y, hy, hybig⟩ :=
      hinf.exists_gt (k ^ ((Nat.digits k x0).length + Fintype.card τ))
    have hylen : (Nat.digits k x0).length + Fintype.card τ < (Nat.digits k y).length := by
      by_contra h
      push Not at h
      have h1 := Nat.lt_base_pow_length_digits (b := k) (m := y) (by omega)
      have h2 := Nat.pow_le_pow_right (n := k) (by omega) h
      omega
    -- Pumping with the value formula
    obtain ⟨f, β, p, hβ, hp, hf, hrec⟩ := pump_pad_val hk N ((hN y x0).mpr hy) hylen
    have hfR : ∀ t, R (f t) x0 := fun t => (hN (f t) x0).mp (hf t)
    -- Restrict to even t: f (2 s) = f 0 + γ gs u s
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
      have hkp : k ^ p % 2 = 1 := by rw [Nat.pow_mod, hoddk]; simp
      obtain ⟨j, hj⟩ : ∃ j, k ^ p = 2 * j + 1 := ⟨k ^ p / 2, by omega⟩
      have : u = 4 * (j * j + j) + 1 := by rw [hu, pow_mul', hj]; ring
      omega
    -- γ = 2^ρ γ'
    have hγ0 : γ ≠ 0 := by
      rw [hγ]; exact Nat.mul_ne_zero (by omega) (by positivity)
    obtain ⟨ρ, γ', hγ'odd, hγeq⟩ := Nat.exists_eq_two_pow_mul_odd hγ0
    have hγ'1 : γ' % 2 = 1 := Nat.odd_iff.mp hγ'odd
    obtain ⟨e, he⟩ := T_iter_add ρ (f 0)
    -- The length K of the climb
    set C0 := 2 ^ r * k ^ Fintype.card τ * k + K' with hC0
    obtain ⟨K, hK2, hKbig⟩ := exists_three_pow_gt (C0 * 2 ^ ρ)
    -- By the 2-adic covering, a point that becomes -1 mod 2^K after ρ steps
    have ha : (3 ^ e * γ') % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hγ'1]; simp
    obtain ⟨s, -, q, hq⟩ := cover u hu4 (3 ^ e * γ') (T^[ρ] (f 0) + 1) ha K 0
    set z := f (2 * s) with hzdef
    have hzR : R z x0 := hfR _
    have hzfin := hbelow z hzR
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
    -- Upper bound on the excursion of `z` with finite lower set
    have hval := l3c_exc_of_fin_W hk hN hch K' hK' hzfin (K + ρ)
    rw [hTK, ← hC0] at hval
    have hzle := le_two_pow_T_iter ρ z
    have hz1 : z + 1 ≤ 2 ^ ρ * (2 ^ K * q) := by
      have h1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
      calc z + 1 ≤ 2 ^ ρ * T^[ρ] z + 2 ^ ρ := by omega
        _ = 2 ^ ρ * (T^[ρ] z + 1) := by ring
        _ = 2 ^ ρ * (2 ^ K * q) := by rw [hm]
    have hb1 : C0 * (z + 1) ≤ C0 * 2 ^ ρ * 2 ^ K * q := by
      calc C0 * (z + 1) ≤ C0 * (2 ^ ρ * (2 ^ K * q)) := Nat.mul_le_mul_left _ hz1
        _ = C0 * 2 ^ ρ * 2 ^ K * q := by ring
    have hb2 : C0 * 2 ^ ρ * 2 ^ K * q < (3 ^ K - 1) * q :=
      Nat.mul_lt_mul_of_pos_right hKbig (by omega)
    have hb3 : (3 ^ K - 1) * q = 3 ^ K * q - q := by rw [Nat.sub_mul, one_mul]
    omega

/-- **The core for even bases that are not powers of 2** (a copy of `AutoWFAccAux.core_even`). -/
theorem l3c_core_even_W {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0)
    (hnp : ¬ ∃ e, k = 2 ^ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (hwf : WellFounded R) (hch : Ch R B r)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K') : False := by
  by_cases hG : ∀ x, {y | R y x}.Finite
  · exact l3c_contra_allfin_W hk hN hch K' hK' hG
  · push Not at hG
    obtain ⟨x1, hx1⟩ := hG
    -- The $G'$ device: the lower sets of the points at good times of the lower elements are all finite
    obtain ⟨x0, hx0G, hbelow⟩ := l3c_min_G' hwf ⟨x1, 0, Or.inl rfl, hx1⟩
    have hinf : {y | R y x0}.Infinite := hx0G
    -- A lower element with many digits
    obtain ⟨y, hy, hybig⟩ :=
      hinf.exists_gt (k ^ ((Nat.digits k x0).length + Fintype.card τ))
    have hylen : (Nat.digits k x0).length + Fintype.card τ < (Nat.digits k y).length := by
      by_contra h
      push Not at h
      have h1 := Nat.lt_base_pow_length_digits (b := k) (m := y) (by omega)
      have h2 := Nat.pow_le_pow_right (n := k) (by omega) h
      omega
    -- Pumping with the value formula
    obtain ⟨f, β, p, hβ, hp, hf, hrec⟩ := pump_pad_val hk N ((hN y x0).mpr hy) hylen
    have hfR : ∀ t, R (f t) x0 := fun t => (hN (f t) x0).mp (hf t)
    set c := Fintype.card τ with hc
    -- The excursion at every point of the orbit of a family point (`l3c_exc_of_fin_W` at good times, `l3c_excW` in between)
    have hB : ∀ t J, (∀ m < J, 2 < T^[m] (f (t + 1))) →
        ∀ i, T^[i] (T^[J] (f (t + 1))) ≤
          ((2 ^ r * k ^ c * k + K') * 2 ^ r + K') * (T^[J] (f (t + 1)) + 1) := by
      intro t J _
      refine l3c_excW hch K' hK' (2 ^ r * k ^ c * k + K') (f (t + 1)) ?_ J
      intro s hg
      exact l3c_exc_of_fin_W hk hN hch K' hK' (hbelow _ (hfR (t + 1)) s hg)
    -- Factor the base as k = 2^a k'
    obtain ⟨ea, k', hk'odd, hkeq⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
    have hk'1 : k' % 2 = 1 := Nat.odd_iff.mp hk'odd
    have hea : 1 ≤ ea := by
      by_contra h0
      have : ea = 0 := by omega
      rw [this, pow_zero, one_mul] at hkeq
      omega
    have hk'3 : 3 ≤ k' := by
      by_contra hlt
      have : k' = 1 := by omega
      exact hnp ⟨ea, by rw [hkeq, this, mul_one]⟩
    -- b = k^p - 1 is odd
    have hkp2 : 2 ≤ k ^ p := by
      calc 2 ≤ k := hk
        _ = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ p := Nat.pow_le_pow_right (by omega) hp
    have hkpev : k ^ p % 2 = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
      rw [hj, pow_succ, Nat.mul_mod, hev]; simp
    obtain ⟨b, hb⟩ : ∃ b, k ^ p - 1 = b := ⟨_, rfl⟩
    have hbodd : b % 2 = 1 := by omega
    have hbz : (b : ℤ) = (k : ℤ) ^ p - 1 := by
      rw [← hb]; push_cast [show 1 ≤ k ^ p by omega]; ring
    -- The linear formula for the values: b f t = b f 0 + β (k^(p t) - 1)
    have hlin : ∀ t, (b : ℤ) * (f t : ℤ) = b * f 0 + β * ((k : ℤ) ^ (p * t) - 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [hrec]
        push_cast
        rw [mul_add, ih, hbz, show p * (t + 1) = p * t + p by ring, pow_add]
        ring
    set h := ea * p with hh
    have hh1 : 1 ≤ h := Nat.mul_pos hea hp
    set w := k' ^ p with hw
    have hw3 : 3 ≤ w := by
      calc 3 ≤ k' := hk'3
        _ = k' ^ 1 := (pow_one k').symm
        _ ≤ k' ^ p := Nat.pow_le_pow_right (by omega) hp
    have hwodd : w % 2 = 1 := by rw [hw, Nat.pow_mod, hk'1]; simp
    have hkpow : ∀ n, (k : ℤ) ^ (p * n) = 2 ^ (h * n) * (w : ℤ) ^ n := by
      intro n
      rw [hkeq, hh, hw]
      push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]
    have hfam : ∀ t, (b : ℤ) * (f (t + 1) : ℤ) =
        ((b : ℤ) * f 0 - β) + 2 ^ (h * t) * (((β * 2 ^ h * w : ℕ) : ℤ) * (w : ℤ) ^ t) := by
      intro t
      rw [hlin, hkpow]
      push_cast
      rw [show h * (t + 1) = h * t + h by ring, pow_add, pow_succ]
      ring
    have hlow : ∀ t, 2 ^ (h * t) ≤ f (t + 1) := by
      intro t
      rw [hrec]
      have h1 : k ^ (p * t) = 2 ^ (h * t) * w ^ t := by
        have := hkpow t
        exact_mod_cast this
      have h2 : 1 ≤ w ^ t := Nat.one_le_pow _ _ (by omega)
      have h3 : 2 ^ (h * t) ≤ k ^ (p * t) := by rw [h1]; exact Nat.le_mul_of_pos_right _ h2
      have h4 : k ^ (p * t) ≤ β * k ^ (p * t) := Nat.le_mul_of_pos_left _ hβ
      omega
    exact AutoWFEven.family_even ((2 ^ r * k ^ c * k + K') * 2 ^ r + K') b hbodd
      ((b : ℤ) * f 0 - β) (β * 2 ^ h * w) w (by positivity) hw3 hwodd h hh1 (fun t => f (t + 1))
      hfam hlow hB

/-- **The core for every base `k ≥ 2`** (the same case split as `autoWF_all`). -/
theorem l3c_window_core {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (hwf : WellFounded R) (hch : Ch R B r) : False := by
  have hbdd := bdd_of_hits (B + 1) (orbit_hitsW hwf (win_of_ch hch))
  obtain ⟨K', hK'⟩ := AutoWF2eX0.orbit_bdd_upto_of hbdd B
  by_cases hoddk : k % 2 = 1
  · exact l3c_core_odd_W (by omega) hoddk hN hwf hch K' hK'
  · by_cases hp : ∃ e, k = 2 ^ e
    · obtain ⟨e, rfl⟩ := hp
      have he : 1 ≤ e := by
        by_contra h0
        have : e = 0 := by omega
        rw [this, pow_zero] at hk
        omega
      exact l3c_core_pow2_W he hN hwf hch
    · exact l3c_core_even_W hk (by omega) hp hN hwf hch K' hK'

end window

/-! ## Main theorems: the (Seg$_D$′) form and the Syracuse form -/

/-- The (Seg$_D$′) form. No transitivity. -/
theorem accSeg : accSeg_stmt.{u} := by
  intro τ _ k hk R N hN hwf D c hper hodd hseg
  have hN' := AutoWFAccAux.restrict_recognized hN hper
  have hwf' : WellFounded (fun y x => R y x ∧ y ∈ D ∧ x ∈ D) := Subrelation.wf (fun h => h.1) hwf
  have hseg' := l3c_segD_restrict hseg
  have hRD : ∀ y x, (R y x ∧ y ∈ D ∧ x ∈ D) → y ∈ D ∧ x ∈ D := fun _ _ h => h.2
  by_cases hoddk : k % 2 = 1
  · exact l3c_core_odd (by omega) hoddk hN' hwf' hodd hRD hseg'
  · by_cases hp : ∃ e, k = 2 ^ e
    · obtain ⟨e, rfl⟩ := hp
      have he : 1 ≤ e := by
        by_contra h0
        have : e = 0 := by omega
        rw [this, pow_zero] at hk
        omega
      exact l3c_core_pow2 he hN' hwf' hodd hRD hseg'
    · exact l3c_core_even hk (by omega) hp hN' hwf' hodd hRD hseg'

/-- For odd `z`, the odd points of the `T`-orbit of `z` (at times `s ≥ 1`) are the iterates `syr^j z` (`j ≥ 1`) of the Syracuse map. -/
lemma l3c_T_odd_syr : ∀ s z, z % 2 = 1 → 1 ≤ s → T^[s] z % 2 = 1 →
    ∃ j, 1 ≤ j ∧ T^[s] z = AutoWFAcc.syr^[j] z := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro z hz hs hsodd
  obtain ⟨hr, heq⟩ := AutoWFAccAux.syr_isRet z hz
  obtain ⟨a, ha⟩ : ∃ a, padicValNat 2 (3 * z + 1) = a := ⟨_, rfl⟩
  rw [ha] at hr heq
  have hsz : AutoWFAcc.syr z = T^[a] z := by
    show (3 * z + 1) / 2 ^ padicValNat 2 (3 * z + 1) = _
    rw [ha, heq]
  have has : a ≤ s := by
    by_contra hlt
    exact hr.2.2 s hs (by omega) hsodd
  have hsyrodd : AutoWFAcc.syr z % 2 = 1 := by rw [hsz]; exact hr.2.1
  rcases Nat.eq_or_lt_of_le has with h | h
  · refine ⟨1, le_rfl, ?_⟩
    rw [← h, ← hsz]; rfl
  · have e : T^[s] z = T^[s - a] (T^[a] z) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    obtain ⟨j, hj, hjeq⟩ := ih (s - a) (by have := hr.1; omega) (AutoWFAcc.syr z) hsyrodd
      (by omega) (by rw [hsz, ← e]; exact hsodd)
    refine ⟨j + 1, by omega, ?_⟩
    rw [e, ← hsz, hjeq, Function.iterate_succ_apply]

/-- Conversely: `syr^j z` (for odd `z`) is odd and is the point at some time `s` of the `T`-orbit (with `s ≥ 1` if `j ≥ 1`). -/
lemma l3c_syr_T : ∀ j z, z % 2 = 1 →
    ∃ s, (1 ≤ j → 1 ≤ s) ∧ AutoWFAcc.syr^[j] z = T^[s] z ∧ AutoWFAcc.syr^[j] z % 2 = 1 := by
  intro j
  induction j with
  | zero => intro z hz; exact ⟨0, fun h => absurd h (by omega), rfl, hz⟩
  | succ j ih =>
    intro z hz
    obtain ⟨hr, heq⟩ := AutoWFAccAux.syr_isRet z hz
    have hsz : AutoWFAcc.syr z = T^[padicValNat 2 (3 * z + 1)] z := by
      show (3 * z + 1) / 2 ^ padicValNat 2 (3 * z + 1) = _
      rw [heq]
    have hsyrodd : AutoWFAcc.syr z % 2 = 1 := by rw [hsz]; exact hr.2.1
    obtain ⟨s, -, hseq, hodd⟩ := ih (AutoWFAcc.syr z) hsyrodd
    refine ⟨s + padicValNat 2 (3 * z + 1), fun _ => by have := hr.1; omega, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hseq, hsz, Function.iterate_add_apply]
    · rw [Function.iterate_succ_apply]; exact hodd

/-- (Seg$_D$′) from the Syracuse form (`D` = the odd numbers). -/
lemma l3c_segD_of_syr {R : ℕ → ℕ → Prop}
    (h : ∀ z j, z % 2 = 1 → 1 ≤ j → 3 ≤ AutoWFAcc.syr^[j] z → R (AutoWFAcc.syr^[j] z) z) :
    SegD {m | m % 2 = 1} R := by
  intro z s hz hs hsD h2
  obtain ⟨j, hj, hjeq⟩ := l3c_T_odd_syr s z hz hs hsD
  rw [hjeq]
  exact h z j hz hj (by rw [← hjeq]; omega)

/-- The Syracuse form. No transitivity. -/
theorem syrSeg : syrSeg_stmt.{u} := by
  intro τ _ k hk R N hN hwf h
  exact accSeg hk hN hwf
    (show ∀ n, n ∈ ({m | m % 2 = 1} : Set ℕ) ↔ n % 2 ^ 1 ∈ ({m | m % 2 = 1} : Set ℕ) from
      fun n => by simp)
    (show ∀ n, n % 2 = 1 → n ∈ ({m | m % 2 = 1} : Set ℕ) from fun _ hn => hn)
    (l3c_segD_of_syr h)

/-- `cor:syracuse`: from `syrSeg_stmt` and transitivity, there is no transitive, well-founded, automatic `R` with
`syr n ≺ n` for every odd `n ≥ 3`. -/
example (h : syrSeg_stmt.{u}) {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, n % 2 = 1 → 3 ≤ n → R (AutoWFAcc.syr n) n := by
  intro hsyr
  have hseg : SegD {m | m % 2 = 1} R :=
    segD_of_trans (fun _ hn => hn) htrans (AutoWFAccAux.syr_desc hsyr)
  refine h hk hN hwf (fun z j hz hj h3 => ?_)
  obtain ⟨s, hs, hseq, hodd⟩ := l3c_syr_T j z hz
  rw [hseq] at h3 hodd ⊢
  exact hseg z s hz (hs hj) hodd (by omega)

/-! ## Main theorems: the (Ch$_{r,B}$) form of `thm:window` -/

/-- For every `B` and every `r ≥ 1`, (Ch$_{r,B}$) fails. No transitivity. -/
theorem windowCh : windowCh_stmt.{u} := by
  intro τ _ k hk R N hN hwf B r hr hch
  exact l3c_window_core hk hN hwf hch

/-- A restatement of `windowCh` (existential form). -/
theorem windowChExists : windowChExists_stmt.{u} := by
  intro τ _ k hk R N hN hwf B r hr
  have hn := windowCh hk hN hwf B r hr
  unfold Ch at hn
  push Not at hn
  obtain ⟨z, J, hJ, hno⟩ := hn
  refine ⟨z, J, ?_, hJ, fun s hs hJs hR => ?_⟩
  · by_contra hlt
    exact (hno 0 (Nat.zero_le _) (by omega)).1 rfl
  · exact (hno s hs hJs).2 hR

/-- The threshold form. -/
theorem thresholdSeg : thresholdSeg_stmt.{u} := by
  intro τ _ k hk R N hN hwf X0 hthr
  refine windowCh hk hN hwf X0 1 le_rfl (fun z J hJ => ⟨J, le_rfl, by omega, ?_⟩)
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · exact Or.inl h0
  · exact Or.inr (hthr z J hpos hJ)

end Collatz.Buchi.R3.F34
