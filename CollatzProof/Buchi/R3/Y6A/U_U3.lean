/-
Implementation of module `U_U3` of Theorem `Y6A.y6a`: upper bounds for the family quantities, one step, the main theorem.
Written proof: the proof of the theorem. The route is a simplification of the written proof's
proof: inside the invariant set `{1 + 3^M D : D ≥ 1}` (`M = J + k^(3N+1)`) build one step of descent (`step`), and
close with a minimal element given by well-foundedness (`main_anyB`). The written proof's $G_R$, $R$, $H_0$, (F4) and Lemma
C are not used. $\rho \le \rho_{\max}$ is obtained, instead of from the written proof's $B' < k^p$ and $H < k^N$, only
from the family formula ($t = 1$) in the conclusion of `pump_top_val` and `len X ≤ l + N + 1` (`E_lt`, `rho_lt`).
-/
import CollatzProof.Buchi.R3.Y6A.Statements
import CollatzProof.Buchi.AutoWF2e
import CollatzProof.Buchi.SyncDicho
import CollatzProof.Buchi.R3.Y6A.U_U1
import CollatzProof.Buchi.R3.Y6A.U_U2

set_option autoImplicit false

namespace Collatz.Buchi.R3.Y6A.I

open Collatz.Buchi

/-- An upper bound for the family quantity (instead of the written proof's $E < k^N(k^N+1)$; it follows from the conclusion of `pump_top_val` alone):
`E = Bv + (k^p - 1) Cv < k^(N+1)`. -/
lemma E_lt {k p l P Bv Cv N X : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    (heq1 : (k ^ p - 1) * X + k ^ l * Bv = (k ^ p - 1) * P + k ^ (l + p * 1) * (Bv + (k ^ p - 1) * Cv))
    (hlen : (Nat.digits k X).length ≤ l + N + 1) : Bv + (k ^ p - 1) * Cv < k ^ (N + 1) := by
  have hw : 2 ≤ k ^ p :=
    calc 2 ≤ k := hk
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ p := Nat.pow_le_pow_right (by omega) hp
  obtain ⟨b, hb⟩ : ∃ b, k ^ p = b + 1 := ⟨k ^ p - 1, by omega⟩
  have hb1 : 1 ≤ b := by omega
  have hbsub : k ^ p - 1 = b := by omega
  rw [hbsub, mul_one, pow_add, hb] at heq1
  rw [hbsub]
  -- `b X = b (P + k^l (Bv + (b+1) Cv))`
  have hX : b * X = b * (P + k ^ l * (Bv + (b + 1) * Cv)) := by
    have : b * X + k ^ l * Bv = b * (P + k ^ l * (Bv + (b + 1) * Cv)) + k ^ l * Bv := by
      rw [heq1]; ring
    omega
  have hX' : X = P + k ^ l * (Bv + (b + 1) * Cv) := Nat.eq_of_mul_eq_mul_left (by omega) hX
  have hXlt : X < k ^ l * k ^ (N + 1) := by
    calc X < k ^ (Nat.digits k X).length := Nat.lt_base_pow_length_digits (by omega)
      _ ≤ k ^ (l + N + 1) := Nat.pow_le_pow_right (by omega) hlen
      _ = k ^ l * k ^ (N + 1) := by rw [← pow_add]; ring_nf
  have hkl : 0 < k ^ l := pow_pos (by omega) _
  have h2 : k ^ l * (Bv + (b + 1) * Cv) < k ^ l * k ^ (N + 1) := by
    calc k ^ l * (Bv + (b + 1) * Cv) ≤ X := by rw [hX']; omega
      _ < k ^ l * k ^ (N + 1) := hXlt
  have h3 : Bv + (b + 1) * Cv < k ^ (N + 1) := Nat.lt_of_mul_lt_mul_left h2
  have h4 : Bv + b * Cv ≤ Bv + (b + 1) * Cv := by
    have : b * Cv ≤ (b + 1) * Cv := Nat.mul_le_mul_right _ (by omega)
    omega
  omega

/-- A uniform upper bound for the radius (instead of the written proof's $\rho \le \rho_{\max}$): `ρ < k^(3N+1)`. -/
lemma rho_lt {k p N E : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hpN : p ≤ N) (hE0 : 0 < E)
    (hE : E < k ^ (N + 1)) : padicValNat 3 E + padicValNat 3 (k ^ (2 * p) - 1) < k ^ (3 * N + 1) := by
  set c := k ^ (2 * p) - 1 with hc
  have hk2p : 4 ≤ k ^ (2 * p) :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
      _ ≤ k ^ (2 * p) := Nat.pow_le_pow_right (by omega) (by omega)
  have hc1 : 1 ≤ c := by omega
  have hcle : c < k ^ (2 * N) := by
    have : k ^ (2 * p) ≤ k ^ (2 * N) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hdvd : 3 ^ (padicValNat 3 E + padicValNat 3 c) ∣ E * c := by
    rw [pow_add]; exact Nat.mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd
  have hEc : 0 < E * c := Nat.mul_pos hE0 (by omega)
  have h1 : 3 ^ (padicValNat 3 E + padicValNat 3 c) ≤ E * c := Nat.le_of_dvd hEc hdvd
  have h2 : E * c < k ^ (3 * N + 1) := by
    calc E * c < k ^ (N + 1) * c := Nat.mul_lt_mul_of_pos_right hE (by omega)
      _ ≤ k ^ (N + 1) * k ^ (2 * N) := Nat.mul_le_mul_left _ hcle.le
      _ = k ^ (3 * N + 1) := by rw [← pow_add]; ring_nf
  have h3 : padicValNat 3 E + padicValNat 3 c < 3 ^ (padicValNat 3 E + padicValNat 3 c) :=
    Nat.lt_pow_self (by norm_num)
  omega

/-- One step: below a point `x > B` of the invariant set `{1 + 3^M D : D ≥ 1}` (`M = J + k^(3N+1)`) there is a point `x' > B` of the same set. -/
lemma step {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (hk3 : ¬ 3 ∣ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) (htrans : ∀ x y z, R x y → R y z → R x z)
    {B : ℕ} (hd : Desc4 B R) {J : ℕ} (hJ1 : 1 ≤ J)
    (hJ : 2 * 3 ^ J * k ^ (Fintype.card τ + 1) ≤ 4 ^ J) (D : ℕ) (hD : 1 ≤ D)
    (hB : B < 1 + 3 ^ (J + k ^ (3 * Fintype.card τ + 1)) * D) :
    ∃ D', 1 ≤ D' ∧ B < 1 + 3 ^ (J + k ^ (3 * Fintype.card τ + 1)) * D' ∧
      R (1 + 3 ^ (J + k ^ (3 * Fintype.card τ + 1)) * D') (1 + 3 ^ (J + k ^ (3 * Fintype.card τ + 1)) * D) := by
  set n := Fintype.card τ with hn
  set ρm := k ^ (3 * n + 1) with hρm
  set M := J + ρm with hM
  set x := 1 + 3 ^ M * D with hx
  have hJM : J ≤ M := by omega
  -- (F2)(F3): `y := T4^[J] x ≺ x`
  have hnd : ∀ i, i < J → ¬ 3 ∣ T4^[i] x := fun i hi => T4_iter_not_dvd M D i (by omega)
  have hyx : R (T4^[J] x) x := chain_T4 htrans hd x J hJ1 hB hnd
  set y := T4^[J] x with hy
  have hyval : y = 1 + 4 ^ J * 3 ^ ρm * D := by
    rw [hy, hx, T4_iter_shadow M D J hJM]
    have : M - J = ρm := by omega
    rw [this]
  -- (F1): the number of digits grows by at least `n + 1`
  have hlen : (Nat.digits k x).length + n + 1 ≤ (Nat.digits k y).length :=
    len_T4_iter hk n M D J hJ hJM hD
  -- The lemma `pump_top_val`
  obtain ⟨f, l, p, P, Bv, Cv, hp1, hpn, hlenl, hC, hfacc, hf1, heq, hfge⟩ :=
    Collatz.Buchi.AutoWF2e.pump_top_val hk N ((hN y x).mpr hyx) hlen
  -- `E < k^(n+1)`, `ρ < k^(3n+1)`
  have heq1 := heq 1
  rw [hf1] at heq1
  have hE : Bv + (k ^ p - 1) * Cv < k ^ (n + 1) := E_lt hk hp1 heq1 hlenl
  have hw : 2 ≤ k ^ p :=
    calc 2 ≤ k := hk
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ p := Nat.pow_le_pow_right (by omega) hp1
  have hE0 : 0 < Bv + (k ^ p - 1) * Cv := by
    have : 0 < (k ^ p - 1) * Cv := Nat.mul_pos (by omega) hC
    omega
  have hρ : padicValNat 3 (Bv + (k ^ p - 1) * Cv) + padicValNat 3 (k ^ (2 * p) - 1) < ρm :=
    rho_lt hk hp1 hpn hE0 hE
  set ρ := padicValNat 3 (Bv + (k ^ p - 1) * Cv) + padicValNat 3 (k ^ (2 * p) - 1) with hρdef
  -- `1 ≡ f 1 = y (mod 3^ρ)`
  have hz : 1 ≡ f 1 [MOD 3 ^ ρ] := by
    rw [hf1, hyval]
    have hdvd : 3 ^ ρ ∣ 4 ^ J * 3 ^ ρm * D := by
      have : 3 ^ ρ ∣ 3 ^ ρm := Nat.pow_dvd_pow 3 hρ.le
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left this _) _
    obtain ⟨r, hr⟩ := hdvd
    rw [hr, Nat.ModEq, Nat.add_mul_mod_self_left]
  -- The cover lemma `cover` with `z = 1`, `m = M`, `t0 = B + 1`
  obtain ⟨t, ht, hft⟩ := cover f hk hk3 hp1 hC heq M 1 (by omega) hz (B + 1)
  -- `f t > B`, `f t ≥ 2`
  have hft_ge : t < f t := by
    calc t < 2 ^ t := Nat.lt_two_pow_self
      _ ≤ k ^ t := Nat.pow_le_pow_left hk t
      _ ≤ k ^ (l + p * t) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ f t := hfge t
  have hftB : B < f t := by omega
  have hft2 : 2 ≤ f t := by omega
  -- `f t = 1 + 3^M D'`
  have h3M : 3 ≤ 3 ^ M :=
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmod : f t % 3 ^ M = 1 := by
    have : f t % 3 ^ M = 1 % 3 ^ M := hft
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hdecomp := Nat.mod_add_div (f t) (3 ^ M)
  rw [hmod] at hdecomp
  refine ⟨f t / 3 ^ M, ?_, ?_, ?_⟩
  · by_contra h0
    have h0' : f t / 3 ^ M = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h0)
    rw [h0', mul_zero] at hdecomp
    omega
  · rw [hdecomp]; exact hftB
  · rw [hdecomp]; exact (hN (f t) x).mp (hfacc t)

theorem main_anyB.{u} : y6a_anyB_stmt.{u} := by
  intro τ _ k hk hk3 R N hN htr hwf B hd
  obtain ⟨J, hJ1, hJ⟩ := exists_J k (Fintype.card τ)
  set M := J + k ^ (3 * Fintype.card τ + 1) with hM
  let S : Set ℕ := {x | ∃ D, 1 ≤ D ∧ B < 1 + 3 ^ M * D ∧ x = 1 + 3 ^ M * D}
  have hS : S.Nonempty := by
    refine ⟨1 + 3 ^ M * (B + 1), B + 1, by omega, ?_, rfl⟩
    have : B + 1 ≤ 3 ^ M * (B + 1) := Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
    omega
  obtain ⟨x0, ⟨D, hD, hB, rfl⟩, hmin⟩ := hwf.has_min S hS
  obtain ⟨D', hD', hB', hR⟩ := step hk hk3 hN htr hd hJ1 hJ D hD hB
  exact hmin _ ⟨D', hD', hB', rfl⟩ hR

theorem main.{u} : y6a_stmt.{u} := y6a_of_anyB main_anyB

end Collatz.Buchi.R3.Y6A.I
