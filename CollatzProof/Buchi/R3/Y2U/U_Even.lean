/-
Implementation of module `U_Even` of `R3/Y2U` (theorem `Y2U.y2u`).
Source: a copy of `autoWF_even` in `CollatzProof/Buchi/AutoWFEven.lean` (from line 286), from the "pumping with value formulas" on.
Changes: `x0 := x`, and soundness `hsound` is used instead of `hfR` (recognition of `≺`).
The bound `hB` on the deviation of the points of the family (and of the orbit points that stay above 2) comes from the hypothesis `hx` instead of `exc_of_fin` (finite lower sets):
if `J = 0`, `hx _ (hsound _ (hf (t+1)))`; if `J ≥ 1`, transitivity and descent (`rel_iter_chain`) give `T^[J] (f (t+1)) ≺ x`.
Finally `family_even C …` (with the constant `C` instead of `k^c k`). Well-foundedness, finite lower sets, and `lemmaB_order` are not used.
-/
import CollatzProof.Buchi.AutoWFEven

set_option autoImplicit false

namespace Collatz.Buchi.R3.Y2U

open Collatz.Buchi

universe u

open Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e Collatz.Buchi.AutoWFEven in
/-- Case (Ae) of the paper's proof: even bases that are not powers of 2. (E3) uses the transitivity and every-step descent of `≺`. -/
theorem even_case {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0)
    (hnp : ¬ ∃ e, k = 2 ^ e) (N : DFA (ℕ × ℕ) τ) {R : ℕ → ℕ → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    (C x : ℕ) (hsound : ∀ z, encPair k z x ∈ N.accepts → R z x)
    (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1))
    (y : ℕ) (hacc : encPair k y x ∈ N.accepts)
    (hlen : (Nat.digits k x).length + Fintype.card τ < (Nat.digits k y).length) : False := by
  -- pumping with value formulas
  obtain ⟨f, β, p, hβ, hp, hf, hrec⟩ := pump_pad_val hk N hacc hlen
  -- the deviation of the points of the family (and of the orbit points that stay above 2) is at most C
  have hB : ∀ t J, (∀ m < J, 2 < T^[m] (f (t + 1))) →
      ∀ i, T^[i] (T^[J] (f (t + 1))) ≤ C * (T^[J] (f (t + 1)) + 1) := by
    intro t J hJ
    apply hx
    rcases Nat.eq_zero_or_pos J with h0 | hpos
    · subst h0; exact hsound _ (hf (t + 1))
    · exact htrans _ _ _ (rel_iter_chain htrans hdesc _ J hJ J hpos le_rfl)
        (hsound _ (hf (t + 1)))
  -- decomposition of the base, k = 2^a k'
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
  -- the linear formula for values, b f t = b f 0 + β (k^(p t) - 1)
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
  exact family_even C b hbodd ((b : ℤ) * f 0 - β) (β * 2 ^ h * w) w
    (by positivity) hw3 hwodd h hh1 (fun t => f (t + 1)) hfam hlow hB

end Collatz.Buchi.R3.Y2U
