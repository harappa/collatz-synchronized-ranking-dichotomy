/-
Implementation of module `U_GAut` of `R3/Y2U` (theorem `Y2U.y2u`).


Source: the "length fact" in the proof of theorem `Y2U.y2u` in the written proof, and the combination of the three cases (A2), (Ao), (Ae) of case A
(including $x = 0$).

Outline:
* `len_add_of_far`: show $k^{\mathrm{len}(x) + n + 1} \le y$ and compare with $y < k^{\mathrm{len}(y)}$.
  If $x = 0$, then $\mathrm{len}(x) = 0$ and $k^{n+1} \le k^{n+2} \le D \le y$. If $x \ge 1$, then from
  $k^{\mathrm{len}(x)} \le kx$ (`Nat.base_pow_length_digits_le`),
  $k \cdot k^{\mathrm{len}(x)+n+1} = k^{\mathrm{len}(x)} k^{n+2} \le k x D \le k y$.
* `goodAut`: by cases on the base.
  Odd bases by `odd_case`, powers of 2 by `long_orbit_sub`, even bases that are not powers of 2 by `even_case`.
-/
import CollatzProof.Buchi.R3.Y2U.U_Key
import CollatzProof.Buchi.R3.Y2U.U_Odd
import CollatzProof.Buchi.R3.Y2U.U_Even

set_option autoImplicit false

namespace Collatz.Buchi.R3.Y2U

open Collatz.Buchi

universe u

namespace UGAut

/-- The content of the length fact: $k^{\mathrm{len}(x) + n + 1} \le y$. -/
lemma pow_len_le {k : ℕ} (hk : 2 ≤ k) (n D x y : ℕ) (hD : k ^ (n + 2) ≤ D)
    (hy : D * (x + 1) ≤ y) :
    k ^ ((Nat.digits k x).length + n + 1) ≤ y := by
  rcases Nat.eq_zero_or_pos x with hx0 | hx0
  · subst hx0
    have h1 : k ^ (n + 1) ≤ k ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Nat.digits_zero, List.length_nil, Nat.zero_add] at *
    omega
  · have hlx : k ^ (Nat.digits k x).length ≤ k * x :=
      Nat.base_pow_length_digits_le k x (by omega) (by omega)
    have hxD : x * k ^ (n + 2) ≤ y := by
      calc x * k ^ (n + 2) ≤ x * D := Nat.mul_le_mul_left _ hD
        _ ≤ D * (x + 1) := by nlinarith
        _ ≤ y := hy
    have hkey : k * k ^ ((Nat.digits k x).length + n + 1) ≤ k * y := by
      calc k * k ^ ((Nat.digits k x).length + n + 1)
          = k ^ (Nat.digits k x).length * k ^ (n + 2) := by ring
        _ ≤ (k * x) * k ^ (n + 2) := Nat.mul_le_mul_right _ hlx
        _ = k * (x * k ^ (n + 2)) := by ring
        _ ≤ k * y := Nat.mul_le_mul_left _ hxD
    exact Nat.le_of_mul_le_mul_left hkey (by omega)

end UGAut

/-- The length fact in the proof of theorem `Y2U.y2u` (including $x = 0$). -/
theorem len_add_of_far {k : ℕ} (hk : 2 ≤ k) (n D x y : ℕ) (hD : k ^ (n + 2) ≤ D)
    (hy : D * (x + 1) ≤ y) :
    (Nat.digits k x).length + n + 2 ≤ (Nat.digits k y).length := by
  have h1 := UGAut.pow_len_le hk n D x y hD hy
  have h2 : y < k ^ (Nat.digits k y).length := Nat.lt_base_pow_length_digits (by omega)
  have h3 : k ^ ((Nat.digits k x).length + n + 1) < k ^ (Nat.digits k y).length :=
    lt_of_le_of_lt h1 h2
  have h4 := (Nat.pow_lt_pow_iff_right (by omega : 1 < k)).mp h3
  omega

/-- The combined form of the three cases (the content of "good" in lemma `F28a.gAut_stmt` of `R3/F28a`): if the accepted pairs for the sequence `x` lie in `≺`
and `Exc C` holds on `↓x`, then the orbit of a long accepted point `y` is at most `k^N (y+1) + KM`. If `k` is not a power of 2,
the hypotheses are contradictory (the conclusion is vacuous). -/
theorem goodAut {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (N : DFA (ℕ × ℕ) τ)
    {R : ℕ → ℕ → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n) (KM : ℕ)
    (hKM : ∀ z, z ≤ k ^ Fintype.card τ * (k ^ (Fintype.card τ + 1) + 1) → ∀ m, T^[m] z ≤ KM)
    (C x : ℕ) (hsound : ∀ z, encPair k z x ∈ N.accepts → R z x)
    (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1))
    (y : ℕ) (hacc : encPair k y x ∈ N.accepts)
    (hlen : (Nat.digits k x).length + Fintype.card τ + 2 ≤ (Nat.digits k y).length) :
    ∀ m, T^[m] y ≤ k ^ Fintype.card τ * (y + 1) + KM := by
  by_cases hodd : k % 2 = 1
  · exact (odd_case (by omega) hodd N C x (fun z hz => hx z (hsound z hz)) y hacc (by omega)).elim
  · by_cases hp : ∃ e, k = 2 ^ e
    · obtain ⟨e, rfl⟩ := hp
      have he : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with h0 | h0
        · subst h0; simp at hk
        · exact h0
      exact long_orbit_sub he N htrans hdesc C x hsound hx KM hKM y hacc (by omega)
    · exact (even_case hk (by omega) hp N htrans hdesc C x hsound hx y hacc (by omega)).elim

end Collatz.Buchi.R3.Y2U
