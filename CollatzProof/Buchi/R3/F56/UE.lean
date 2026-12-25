import CollatzProof.Buchi.R3.F56.UA

/-!
# `lemmaQ` and the covering step of `thm1_stmt`

Proves `lemmaQ` and the covering step of `thm1_stmt`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F56

open Collatz.Buchi

/-- **`lemmaQ`**: it is impossible that `R` is restricted to `D` (`hRD`), (H$_D$) holds, `P ∈ D`, `P ≡ r_κ`,
`(3/2)^κ > 2^{c+1} k^{N+1}` (`N` is the number of states), and `↓P` is finite. -/
theorem lemmaQ {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) {D : Set ℕ} (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hH : HD D R) {c d0 κ : ℕ}
    (hκ : 2 ^ (c + 1) * k ^ (Fintype.card τ + 1) * 2 ^ κ < 3 ^ κ)
    (hcls : ∀ n, n % 2 ^ c = d0 → n ∈ D) (r : ℕ)
    (hrP : ∀ Q, Q % 2 ^ (2 * c + κ) = r →
      Q % 2 ^ c = d0 ∧ T^[c + κ] Q % 2 ^ c = d0 ∧ 3 ^ κ * Q ≤ 2 ^ (c + κ) * T^[c + κ] Q)
    {Q : ℕ} (hQ : Q % 2 ^ (2 * c + κ) = r) (hQ1 : 1 ≤ Q) (hfin : {y | R y Q}.Finite) : False := by
  obtain ⟨hQd, hPd, hgrow⟩ := hrP Q hQ
  set P' := T^[c + κ] Q with hP'
  have hQD : Q ∈ D := hcls Q hQd
  have hPD : P' ∈ D := hcls P' hPd
  set K := k ^ Fintype.card τ with hK
  set A := 2 ^ c with hA
  set B := 2 ^ κ with hB
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have hκ' : 2 * A * (K * k) * B < 3 ^ κ := by
    have e : 2 ^ (c + 1) * k ^ (Fintype.card τ + 1) * 2 ^ κ = 2 * A * (K * k) * B := by
      rw [hA, hK, hB, pow_succ, pow_succ]; ring
    rw [← e]; exact hκ
  -- `κ ≥ 1`
  have hκ1 : 1 ≤ κ := by
    rcases Nat.eq_zero_or_pos κ with h0 | h0
    · exfalso
      rw [h0, pow_zero] at hκ'
      have : 1 ≤ 2 * A * (K * k) * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    · exact h0
  have hgrow' : 3 ^ κ * Q ≤ A * B * P' := by
    have e : 2 ^ (c + κ) = A * B := by rw [hA, hB, pow_add]
    rw [← e]; exact hgrow
  -- `2 A K k B Q < A B P'`
  have hlow : 2 * A * (K * k) * B * Q < A * B * P' :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hκ' (by omega)) hgrow'
  have hP2 : 2 < P' := by
    have hAB : 1 ≤ A * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
    by_contra h
    push Not at h
    have h1 : A * B * P' ≤ A * B * 2 := Nat.mul_le_mul_left _ h
    have h2 : A * B * 4 ≤ 2 * A * (K * k) * B * Q := by
      have hKk : 2 ≤ K * k := le_trans (by omega) (Nat.mul_le_mul hK1 (le_refl k))
      have : A * B * 4 ≤ A * B * (2 * (K * k) * Q) := by
        apply Nat.mul_le_mul_left
        nlinarith
      calc A * B * 4 ≤ A * B * (2 * (K * k) * Q) := this
        _ = 2 * A * (K * k) * B * Q := by ring
    omega
  have hrel : R P' Q := hH Q (c + κ) hQD (by omega) hPD hP2
  have hval : P' < K * (k * Q + 1) :=
    lt_of_len_le (by omega) (AutoWF.len_le_of_rel_fin (by omega) hN hfin hrel)
  -- `A B P' < A B K (k Q + 1) ≤ 2 A K k B Q`
  have hup : A * B * P' < A * B * (K * (k * Q + 1)) :=
    Nat.mul_lt_mul_of_pos_left hval (by positivity)
  have hKQ : K * (k * Q + 1) ≤ 2 * (K * k) * Q := by
    have : K ≤ K * k * Q := by
      calc K = K * 1 * 1 := by ring
        _ ≤ K * k * Q := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hQ1
    nlinarith
  have hup2 : A * B * (K * (k * Q + 1)) ≤ 2 * A * (K * k) * B * Q := by
    calc A * B * (K * (k * Q + 1)) ≤ A * B * (2 * (K * k) * Q) := Nat.mul_le_mul_left _ hKQ
      _ = 2 * A * (K * k) * B * Q := by ring
  omega

/-- **The covering step of `thm1_stmt`** (`G ≠ ∅`): `R` is restricted to `D`, transitive, and (H$_D$) holds.
Below an `x0` with infinite lower set there is a point `P ≥ 1` in a class `r mod 2^Mod` contained in `D`
(the family `f(t+1) = f(t) + β k^{pt}` of `pump_pad_val`; `T^ρ` removes the power of 2 in `β`; `cover`. Odd bases). -/
theorem thm1_cover {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hko : k % 2 = 1)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) {D : Set ℕ} (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hH : HD D R) {x0 : ℕ} (hx0 : ¬ {y | R y x0}.Finite) (Mod r : ℕ) (hr : r < 2 ^ Mod)
    (hrD : ∀ Q, Q % 2 ^ Mod = r → Q ∈ D) :
    ∃ P, R P x0 ∧ P % 2 ^ Mod = r ∧ 1 ≤ P := by
  have hk : 2 ≤ k := by omega
  have hinf : {y | R y x0}.Infinite := hx0
  -- A lower element with many digits (the same as the step in `core_odd`)
  obtain ⟨y, hy, hybig⟩ :=
    hinf.exists_gt (k ^ ((Nat.digits k x0).length + Fintype.card τ))
  have hylen : (Nat.digits k x0).length + Fintype.card τ < (Nat.digits k y).length := by
    by_contra h
    push Not at h
    have h1 := Nat.lt_base_pow_length_digits (b := k) (m := y) (by omega)
    have h2 := Nat.pow_le_pow_right (n := k) (by omega) h
    omega
  -- Pumping with the value formula
  obtain ⟨f, β, p, hβ, hp, hf, hrec⟩ := AutoWF.pump_pad_val hk N ((hN y x0).mpr hy) hylen
  have hfR : ∀ t, R (f t) x0 := fun t => (hN (f t) x0).mp (hf t)
  set u := k ^ (2 * p) with hu
  set γ := β * (1 + k ^ p) with hγ
  have hz : ∀ s, f (2 * s) = f 0 + γ * AutoWF.gs u s := by
    intro s
    induction s with
    | zero => simp [AutoWF.gs]
    | succ s ih =>
      have h2 : 2 * (s + 1) = (2 * s + 1) + 1 := by ring
      rw [h2, hrec, hrec, ih, AutoWF.gs]
      have e1 : k ^ (p * (2 * s)) = u ^ s := by rw [hu, ← pow_mul]; congr 1; ring
      have e2 : k ^ (p * (2 * s + 1)) = k ^ p * u ^ s := by
        rw [hu, ← pow_mul, ← pow_add]; congr 1; ring
      rw [e1, e2, hγ]; ring
  have hu4 : u % 4 = 1 := by
    have hkp : k ^ p % 2 = 1 := by rw [Nat.pow_mod, hko]; simp
    obtain ⟨j, hj⟩ : ∃ j, k ^ p = 2 * j + 1 := ⟨k ^ p / 2, by omega⟩
    have : u = 4 * (j * j + j) + 1 := by rw [hu, pow_mul', hj]; ring
    omega
  have hu1 : 1 ≤ u := by omega
  have hγ0 : γ ≠ 0 := by
    rw [hγ]; exact Nat.mul_ne_zero (by omega) (by positivity)
  obtain ⟨ρ, γ', hγ'odd, hγeq⟩ := Nat.exists_eq_two_pow_mul_odd hγ0
  have hγ'1 : γ' % 2 = 1 := Nat.odd_iff.mp hγ'odd
  obtain ⟨e, he⟩ := AutoWF.T_iter_add ρ (f 0)
  have ha : (3 ^ e * γ') % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, hγ'1]; simp
  -- The 2-adic covering: `T^ρ (f (2 s)) ≡ r (mod 2^Mod)`, `s ≥ 3`
  obtain ⟨s, hs3, q, hq⟩ :=
    AutoWF.cover u hu4 (3 ^ e * γ') (T^[ρ] (f 0) + (2 ^ Mod - r)) ha Mod 3
  set z := f (2 * s) with hzdef
  have hzR : R z x0 := hfR _
  have hzval : z = f 0 + 2 ^ ρ * (γ' * AutoWF.gs u s) := by
    rw [hzdef, hz, hγeq]; ring
  set P := T^[ρ] z with hPdef
  have hTρ : P = T^[ρ] (f 0) + 3 ^ e * (γ' * AutoWF.gs u s) := by
    rw [hPdef, hzval, he]
  have hPq : P + (2 ^ Mod - r) = 2 ^ Mod * q := by
    rw [hTρ, ← hq]; ring
  -- `P ≥ 3`
  have hP3 : 3 ≤ P := by
    have hg : 3 ≤ AutoWF.gs u s := le_trans hs3 (AutoWF.le_gs u hu1 s)
    have h1 : 1 ≤ 3 ^ e * γ' := by
      have : 3 ^ e * γ' ≠ 0 := by
        apply Nat.mul_ne_zero (by positivity); omega
      omega
    have : 3 ≤ 3 ^ e * (γ' * AutoWF.gs u s) := by
      rw [← mul_assoc]
      calc 3 = 1 * 3 := by ring
        _ ≤ 3 ^ e * γ' * AutoWF.gs u s := Nat.mul_le_mul h1 hg
    omega
  -- `P ≡ r (mod 2^Mod)`
  have hPr : P % 2 ^ Mod = r := by
    have hrlt := hr
    generalize hAA : 2 ^ Mod = AA at hPq hrlt ⊢
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, mul_zero] at hPq; omega
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have hP' : P = AA * q' + r := by
        rw [Nat.mul_add, mul_one] at hPq
        omega
      rw [hP', Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
  refine ⟨P, ?_, hPr, by omega⟩
  -- `P ≺ x0`
  rcases Nat.eq_zero_or_pos ρ with hρ0 | hρ0
  · have : P = z := by rw [hPdef, hρ0]; rfl
    rw [this]; exact hzR
  · have hzD : z ∈ D := (hRD z x0 hzR).1
    have hPD : P ∈ D := hrD P hPr
    have hPz : R P z := hH z ρ hzD hρ0 hPD (by omega)
    exact htrans _ _ _ hPz hzR

end Collatz.Buchi.R3.F56
