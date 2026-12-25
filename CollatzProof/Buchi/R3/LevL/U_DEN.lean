/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_DEN`.
Proves `den_pstar`.
The proof: in $\mathrm{den}(q_j)\cdot g = \xi.\mathrm{den}\,\eta.\mathrm{den}\,\Pi^j$, the cofactor $g$
divides the number $G_0 = \lvert\eta.\mathrm{num}\rvert\,\xi.\mathrm{den}^2\,\eta.\mathrm{den}$, which does not depend on $j$.
The hypotheses `hgt` ($2^L < \Pi$), `hξ` and `hη` are not used. $C_\kappa := G_0$. The auxiliary lemmas are in the namespace `UDEN`.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_CONG

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UDEN

/-- If $q = N/M$ ($M > 0$), then $\mathrm{den}(q) \cdot g = M$ and $g \mid N$. -/
theorem den_split (q : ℚ) (N : ℤ) (M : ℕ) (hM : 0 < M) (hq : q * M = N) :
    ∃ g : ℕ, M = q.den * g ∧ (g : ℤ) ∣ N := by
  have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq' : q = Rat.divInt N (M : ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast; rw [← hq]; field_simp
  have hd := Rat.den_dvd N (M : ℤ)
  rw [← hq'] at hd
  have hd' : q.den ∣ M := by exact_mod_cast hd
  obtain ⟨g, hg⟩ := hd'
  refine ⟨g, hg, ⟨q.num, ?_⟩⟩
  have h1 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  have h2 : (N : ℚ) = (q.num : ℚ) * g := by
    rw [← hq, h1, hg]; push_cast; ring
  have h3 : N = q.num * g := by exact_mod_cast h2
  rw [h3]; ring

end UDEN

open UDEN

/-- The denominator of $q_j := \xi + \eta(2^L/\Pi)^j$ divides $\xi.\mathrm{den}\cdot\eta.\mathrm{den}\cdot\Pi^j$,
is divisible by $p^{c(p)+1}$ for each prime factor $p$ of $\Pi$ ($j \ge j_1$), and $\Pi^j \le C_\kappa\cdot\mathrm{den}$. -/
theorem den_pstar (ξ η : ℚ) (hξ : Odd ξ.den) (hη : Odd η.den) (hη0 : η ≠ 0) (L Pm : ℕ) (hPm : Odd Pm)
    (hgt : 2 ^ L < Pm) (c : ℕ → ℕ) :
    ∃ j₁ Cκ : ℕ, 1 ≤ Cκ ∧ ∀ j, j₁ ≤ j →
      (ξ + η * ((2 : ℚ) ^ L / Pm) ^ j).den ∣ ξ.den * η.den * Pm ^ j ∧
      (∀ p ∈ Pm.primeFactors, p ^ (c p + 1) ∣ (ξ + η * ((2 : ℚ) ^ L / Pm) ^ j).den) ∧
      Pm ^ j ≤ Cκ * (ξ + η * ((2 : ℚ) ^ L / Pm) ^ j).den := by
  set A := ξ.den with hA
  set B := η.den with hB
  have hA0 : 0 < A := ξ.den_pos
  have hB0 : 0 < B := η.den_pos
  have hPm0 : 0 < Pm := hPm.pos
  have hb0 : η.num ≠ 0 := Rat.num_ne_zero.2 hη0
  set G0 := η.num.natAbs * A * (A * B) with hG0
  have hG0pos : 0 < G0 := by
    have : 0 < η.num.natAbs := Int.natAbs_pos.2 hb0
    positivity
  refine ⟨∑ p ∈ Pm.primeFactors, (c p + 1 + padicValNat p G0), G0, hG0pos, fun j hj => ?_⟩
  set q := ξ + η * ((2 : ℚ) ^ L / Pm) ^ j with hqdef
  set N : ℤ := ξ.num * B * Pm ^ j + η.num * A * 2 ^ (L * j) with hN
  set M : ℕ := A * B * Pm ^ j with hM
  have hMpos : 0 < M := by positivity
  have hqM : q * M = N := by
    have hξd : ξ * A = ξ.num := Rat.mul_den_eq_num ξ
    have hηd : η * B = η.num := Rat.mul_den_eq_num η
    have hPmq : (Pm : ℚ) ≠ 0 := by exact_mod_cast hPm0.ne'
    have hw : ((2 : ℚ) ^ L / Pm) ^ j * (Pm : ℚ) ^ j = 2 ^ (L * j) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hPmq), ← pow_mul]
    rw [hqdef, hM, hN]
    push_cast
    linear_combination ((B : ℚ) * (Pm : ℚ) ^ j) * hξd + ((A : ℚ) * ((2 : ℚ) ^ L / Pm) ^ j * (Pm : ℚ) ^ j) * hηd +
      ((η.num : ℚ) * (A : ℚ)) * hw
  obtain ⟨g, hg, hgN⟩ := den_split q N M hMpos hqM
  have hden0 : q.den ≠ 0 := q.den_nz
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg; omega
  -- g divides the number G0, which does not depend on j
  have hgM : g ∣ Pm ^ j * (A * B) := ⟨q.den, by rw [Nat.mul_comm g, ← hg, hM]; ring⟩
  have hgG : g ∣ G0 := by
    have h1 : g ∣ Nat.gcd g (Pm ^ j) * (A * B) := Nat.dvd_gcd_mul_iff_dvd_mul.2 hgM
    set h := Nat.gcd g (Pm ^ j) with hh
    have hhg : h ∣ g := Nat.gcd_dvd_left _ _
    have hhP : h ∣ Pm ^ j := Nat.gcd_dvd_right _ _
    have hhN : (h : ℤ) ∣ N := dvd_trans (Int.natCast_dvd_natCast.2 hhg) hgN
    have hhP' : (h : ℤ) ∣ ξ.num * B * Pm ^ j :=
      dvd_mul_of_dvd_right (by exact_mod_cast hhP) _
    have hh2 : (h : ℤ) ∣ η.num * A * 2 ^ (L * j) := by
      have := dvd_sub hhN hhP'
      rw [hN] at this
      simpa using this
    have hh3 : h ∣ η.num.natAbs * A * 2 ^ (L * j) := by
      have := Int.natAbs_dvd_natAbs.2 hh2
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime h (2 ^ (L * j)) :=
      Nat.Coprime.coprime_dvd_left hhP (Nat.Coprime.pow _ _ (Nat.coprime_two_right.2 hPm))
    have hh4 : h ∣ η.num.natAbs * A := Nat.Coprime.dvd_of_dvd_mul_right hcop hh3
    exact dvd_trans h1 (Nat.mul_dvd_mul_right hh4 _)
  refine ⟨⟨g, hg⟩, fun p hp => ?_, ?_⟩
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpPm : p ∣ Pm := Nat.dvd_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpp⟩
    have hjp : c p + 1 + padicValNat p G0 ≤ j :=
      le_trans (Finset.single_le_sum (f := fun p => c p + 1 + padicValNat p G0) (fun _ _ => Nat.zero_le _) hp) hj
    have hpj : p ^ j ∣ M := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpPm j) _
    have hvM : j ≤ padicValNat p M := (padicValNat_dvd_iff_le hMpos.ne').1 hpj
    have hmul : padicValNat p M = padicValNat p q.den + padicValNat p g := by
      rw [hg]; exact padicValNat.mul hden0 hg0
    have hvg : padicValNat p g ≤ padicValNat p G0 := by
      have : p ^ padicValNat p g ∣ G0 := dvd_trans pow_padicValNat_dvd hgG
      exact (padicValNat_dvd_iff_le hG0pos.ne').1 this
    exact (padicValNat_dvd_iff_le hden0).2 (by omega)
  · have hgle : g ≤ G0 := Nat.le_of_dvd hG0pos hgG
    calc Pm ^ j ≤ M := by
          rw [hM]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hA0 hB0)
      _ = q.den * g := hg
      _ ≤ q.den * G0 := Nat.mul_le_mul_left _ hgle
      _ = G0 * q.den := Nat.mul_comm _ _

end Collatz.Buchi.R3.LevL
