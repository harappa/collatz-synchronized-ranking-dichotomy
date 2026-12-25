/-
Proposition `LevL.lev_stmt` and theorem `LevL.thmL_stmt`: implementation of the module `U_EXC`. Proves `excess_point`, without `sorry`.
Written proof: the arithmetic of two of its lemmas (combined in `excess_point`). Upstream, only the declarations of the modules `U_CONG`, `U_NTB`, `U_DEN` (`exists_omega0`, `nt4`,
`den_pstar`) are used. The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LevL.UEXC`.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_CONG
import CollatzProof.Buchi.R3.LevL.U_NTB
import CollatzProof.Buchi.R3.LevL.U_DEN

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UEXC

/-- $n^j$ divides $\prod_{p \mid n} p^{jn}$. -/
theorem pow_dvd_prod_primeFactors (n j : ℕ) (hn : n ≠ 0) :
    n ^ j ∣ ∏ p ∈ n.primeFactors, p ^ (j * n) := by
  have h := Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← h]
  rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  rw [← pow_mul]
  apply pow_dvd_pow
  have := Nat.factorization_lt p hn
  nlinarith

/-- A divisor of an odd denominator is odd. -/
theorem odd_den_div (e : ℤ) (b : ℕ) (hb : Odd b) : Odd ((e : ℚ) / (b : ℚ)).den := by
  have h := Rat.den_dvd e (b : ℤ)
  rw [Rat.divInt_eq_div] at h
  push_cast at h
  have h' : ((e : ℚ) / (b : ℚ)).den ∣ b := by exact_mod_cast h
  exact Odd.of_dvd_nat hb h'

end UEXC

open UEXC in
/-- The arithmetic of two lemmas of the written proof: there are natural numbers $x \ne q_j$ that are 2-adically close to $q_j$ up to $2^K$ and of size at most
$C2^K/\Pi^j$, with $K$ and $x$ arbitrarily large ($C, j_1$ do not depend on $j, K$). -/
theorem excess_point (ξ η : ℚ) (hξ : Odd ξ.den) (hη : Odd η.den) (hη0 : η ≠ 0) (L Pm : ℕ) (hPm : Odd Pm)
    (hgt : 2 ^ L < Pm) :
    ∃ C j₁ : ℕ, ∀ j, j₁ ≤ j → ∀ K₀ X₀ : ℕ, ∃ K x : ℕ, K₀ ≤ K ∧ X₀ ≤ x ∧
      (x : ℚ) ≠ ξ + η * ((2 : ℚ) ^ L / Pm) ^ j ∧
      Cong2 K (x : ℚ) (ξ + η * ((2 : ℚ) ^ L / Pm) ^ j) ∧ x * Pm ^ j ≤ C * 2 ^ K := by
  classical
  -- Constants (not depending on $j$)
  have hDodd : Odd (ξ.den * η.den) := hξ.mul hη
  have hPm0 : Pm ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.2 hPm) ⟨0, rfl⟩
  have hP : ∀ p ∈ Pm.primeFactors, p.Prime ∧ p ≠ 2 := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hPm) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨o, ho1, hoD, hoP⟩ := exists_omega0 (ξ.den * η.den) hDodd Pm.primeFactors hP
  have hω2 : 2 ≤ 2 ^ o := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ o := Nat.pow_le_pow_right (by norm_num) ho1
  obtain ⟨j₁, Cκ, _hCκ, hden⟩ :=
    den_pstar ξ η hξ hη hη0 L Pm hPm hgt (fun p => padicValNat p (2 ^ o - 1))
  -- $Q_0 := D\prod p^{c_p}$
  have hQpos : 0 < ξ.den * η.den * ∏ p ∈ Pm.primeFactors, p ^ padicValNat p (2 ^ o - 1) := by
    apply Nat.mul_pos (Nat.mul_pos ξ.den_pos η.den_pos)
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  generalize hQ : ξ.den * η.den * ∏ p ∈ Pm.primeFactors, p ^ padicValNat p (2 ^ o - 1) = Q₀ at hQpos
  refine ⟨Cκ * (Q₀ + 1), j₁, fun j hj K₀ X₀ => ?_⟩
  obtain ⟨hb1, hb2, hb3⟩ := hden j hj
  generalize hq : ξ + η * ((2 : ℚ) ^ L / Pm) ^ j = q at hb1 hb2 hb3 ⊢
  -- $q = a/b$
  have hbpos : 0 < q.den := q.den_pos
  have hbodd : Odd q.den :=
    Odd.of_dvd_nat (hDodd.mul (hPm.pow)) hb1
  -- Each prime factor $\ell \mid b$ divides $Q_0$
  have hprimeQ : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q.den → ℓ ∣ Q₀ := by
    intro ℓ hℓ hℓb
    rw [← hQ]
    rcases (Nat.Prime.dvd_mul hℓ).1 (hℓb.trans hb1) with h | h
    · exact h.trans (dvd_mul_right _ _)
    · have hℓP : ℓ ∈ Pm.primeFactors :=
        Nat.mem_primeFactors.2 ⟨hℓ, hℓ.dvd_of_dvd_pow h, hPm0⟩
      have h1 : 1 ≤ padicValNat ℓ (2 ^ o - 1) := hoP ℓ hℓP
      have h2 : ℓ ∣ ℓ ^ padicValNat ℓ (2 ^ o - 1) := dvd_pow_self ℓ (by omega)
      exact (h2.trans (Finset.dvd_prod_of_mem (fun p => p ^ padicValNat p (2 ^ o - 1)) hℓP)).trans
        (dvd_mul_left _ _)
  -- $\varepsilon \in [1, Q_0]$, $\varepsilon \equiv -a \pmod{Q_0}$
  have hQZ : (0 : ℤ) < Q₀ := by exact_mod_cast hQpos
  set εZ : ℤ := (-q.num - 1) % (Q₀ : ℤ) + 1 with hεZ
  have hε0 : 0 ≤ (-q.num - 1) % (Q₀ : ℤ) := Int.emod_nonneg _ hQZ.ne'
  have hεlt : (-q.num - 1) % (Q₀ : ℤ) < Q₀ := Int.emod_lt_of_pos _ hQZ
  have hε1 : 1 ≤ εZ := by omega
  have hεQ : εZ ≤ Q₀ := by omega
  have hεmod : (Q₀ : ℤ) ∣ εZ + q.num := by
    have h := (Int.mod_modEq (-q.num - 1) (Q₀ : ℤ)).dvd
    have : εZ + q.num = -((-q.num - 1) - (-q.num - 1) % (Q₀ : ℤ)) := by rw [hεZ]; ring
    rw [this]; exact (dvd_neg).2 h
  set ε : ℕ := εZ.toNat with hεdef
  have hεcast : (ε : ℤ) = εZ := Int.toNat_of_nonneg (by omega)
  -- $\gcd(\varepsilon, b) = 1$
  have hcop : Nat.Coprime ε q.den := by
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓε hℓb
    have hℓQ := hprimeQ ℓ hℓ hℓb
    have hℓa : (ℓ : ℤ) ∣ q.num := by
      have h1 : (ℓ : ℤ) ∣ εZ := by rw [← hεcast]; exact_mod_cast hℓε
      have h2 : (ℓ : ℤ) ∣ εZ + q.num := (Int.natCast_dvd_natCast.2 hℓQ).trans hεmod
      have := dvd_sub h2 h1
      simpa using this
    have hℓa' : ℓ ∣ q.num.natAbs := Int.ofNat_dvd_left.1 hℓa
    have := Nat.dvd_gcd hℓa' hℓb
    rw [q.reduced] at this
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 this)
  -- $u \equiv -a\varepsilon^{-1} \pmod b$
  have hgcdZ : Int.gcd (ε : ℤ) (q.den : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hcop
  have hbez := Int.gcd_eq_gcd_ab (ε : ℤ) (q.den : ℤ)
  rw [hgcdZ] at hbez
  set A := Int.gcdA (ε : ℤ) (q.den : ℤ)
  set Bz := Int.gcdB (ε : ℤ) (q.den : ℤ)
  have hbZ : (0 : ℤ) < q.den := by exact_mod_cast hbpos
  set uZ : ℤ := (-q.num * A) % (q.den : ℤ) with huZ
  have hu0 : 0 ≤ uZ := Int.emod_nonneg _ hbZ.ne'
  set u : ℕ := uZ.toNat with hudef
  have hucast : (u : ℤ) = uZ := Int.toNat_of_nonneg hu0
  have huε : (q.den : ℤ) ∣ (u : ℤ) * ε + q.num := by
    rw [hucast]
    have h := (Int.mod_modEq (-q.num * A) (q.den : ℤ)).dvd
    have : uZ * ε + q.num = -((-q.num * A) - (-q.num * A) % (q.den : ℤ)) * ε
        + q.den * (q.num * Bz) := by
      have : (1 : ℤ) = ε * A + q.den * Bz := by exact_mod_cast hbez
      rw [huZ]
      linear_combination q.num * this
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right ((dvd_neg).2 h) _) (dvd_mul_right _ _)
  -- $u \equiv 1 \pmod{\gcd(b, Q_0)}$
  have hu1 : u ≡ 1 [MOD Nat.gcd q.den (ξ.den * η.den * ∏ p ∈ Pm.primeFactors,
      p ^ padicValNat p (2 ^ o - 1))] := by
    rw [hQ]
    rw [← Int.natCast_modEq_iff]
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    have hg1 : ((Nat.gcd q.den Q₀ : ℕ) : ℤ) ∣ (q.den : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
    have hg2 : ((Nat.gcd q.den Q₀ : ℕ) : ℤ) ∣ (Q₀ : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
    have hmul : ((Nat.gcd q.den Q₀ : ℕ) : ℤ) ∣ ((u : ℤ) - ((1 : ℕ) : ℤ)) * ε := by
      have : ((u : ℤ) - ((1 : ℕ) : ℤ)) * ε = ((u : ℤ) * ε + q.num) - (εZ + q.num) := by
        rw [hεcast]; push_cast; ring
      rw [this]
      exact dvd_sub (hg1.trans huε) (hg2.trans hεmod)
    have hcop' : IsCoprime ((Nat.gcd q.den Q₀ : ℕ) : ℤ) (ε : ℤ) :=
      Nat.isCoprime_iff_coprime.2 (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) hcop.symm)
    exact hcop'.dvd_of_dvd_mul_right hmul
  -- By `nt4`, $2^{os} \equiv u \pmod b$
  have hbdvd : q.den ∣ ξ.den * η.den * ∏ p ∈ Pm.primeFactors, p ^ (j * Pm) :=
    hb1.trans (mul_dvd_mul_left _ (pow_dvd_prod_primeFactors Pm j hPm0))
  have hbc : ∀ p ∈ Pm.primeFactors, p ∣ q.den → p ^ padicValNat p (2 ^ o - 1) ∣ q.den := by
    intro p hp _
    exact (pow_dvd_pow p (Nat.le_succ _)).trans (hb2 p hp)
  obtain ⟨s, hs⟩ := nt4 (ξ.den * η.den) (j * Pm) Pm.primeFactors hP (2 ^ o) hω2 hoD hoP q.den hbpos
    hbdvd hbc u hu1
  -- $K := os + R\varphi(b)$
  set R : ℕ := K₀ + q.num.natAbs + X₀ * q.den + 1 with hR
  set K : ℕ := o * s + R * Nat.totient q.den with hK
  have htot : 1 ≤ Nat.totient q.den := Nat.totient_pos.2 hbpos
  have hRK : R ≤ K := by
    have : R * 1 ≤ R * Nat.totient q.den := Nat.mul_le_mul_left _ htot
    omega
  have hK2 : R < 2 ^ K := lt_of_le_of_lt hRK Nat.lt_two_pow_self
  have h2K : 2 ^ K ≡ u [MOD q.den] := by
    have h1 : 2 ^ Nat.totient q.den ≡ 1 [MOD q.den] :=
      Nat.ModEq.pow_totient (Nat.coprime_two_left.2 hbodd)
    have h2 : (2 ^ Nat.totient q.den) ^ R ≡ 1 [MOD q.den] := by
      simpa using h1.pow R
    have : 2 ^ K = (2 ^ o) ^ s * (2 ^ Nat.totient q.den) ^ R := by
      rw [hK, mul_comm R (Nat.totient q.den), pow_add, pow_mul, pow_mul]
    rw [this]
    simpa using hs.mul h2
  -- $b \mid a + \varepsilon 2^K$
  have hdvd : (q.den : ℤ) ∣ q.num + (ε : ℤ) * 2 ^ K := by
    have h := (Int.natCast_modEq_iff.2 h2K)
    have h3 : (q.den : ℤ) ∣ (ε : ℤ) * ((u : ℤ) - (2 : ℤ) ^ K) := by
      have := h.dvd
      push_cast at this
      exact Dvd.dvd.mul_left this _
    have : q.num + (ε : ℤ) * 2 ^ K = ((u : ℤ) * ε + q.num) - (ε : ℤ) * ((u : ℤ) - (2 : ℤ) ^ K) := by
      ring
    rw [this]
    exact dvd_sub huε h3
  -- $x := (a + \varepsilon 2^K)/b$
  have hε1' : 1 ≤ ε := by omega
  have habs : -(q.num.natAbs : ℤ) ≤ q.num := by cases Int.natAbs_eq q.num <;> omega
  have hK2Z : (R : ℤ) < (2 : ℤ) ^ K := by exact_mod_cast hK2
  have hR' : (R : ℤ) = K₀ + q.num.natAbs + X₀ * q.den + 1 := by rw [hR]; push_cast; ring
  have hε2K : (2 : ℤ) ^ K ≤ (ε : ℤ) * 2 ^ K := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ ε by exact_mod_cast hε1')
      (show (0 : ℤ) ≤ 2 ^ K by positivity)
    simpa using h
  have hK0 : (0 : ℤ) ≤ K₀ := by positivity
  have hX0b : (0 : ℤ) ≤ X₀ * q.den := by positivity
  have hnum_nonneg : 0 ≤ q.num + (ε : ℤ) * 2 ^ K := by
    linarith only [habs, hK2Z, hR', hε2K, hK0, hX0b]
  set xZ : ℤ := (q.num + (ε : ℤ) * 2 ^ K) / (q.den : ℤ) with hxZ
  have hxb : xZ * q.den = q.num + (ε : ℤ) * 2 ^ K := Int.ediv_mul_cancel hdvd
  have hx0 : 0 ≤ xZ := by
    by_contra hneg
    have : xZ * q.den < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hbZ
    linarith only [this, hxb, hnum_nonneg]
  set x : ℕ := xZ.toNat with hxdef
  have hxcast : (x : ℤ) = xZ := Int.toNat_of_nonneg hx0
  have hxbN : (x : ℤ) * q.den = q.num + (ε : ℤ) * 2 ^ K := by rw [hxcast]; exact hxb
  -- The formula for the value (rationals)
  have hbQ : (q.den : ℚ) ≠ 0 := by exact_mod_cast hbpos.ne'
  have hdiff : (x : ℚ) - q = (ε : ℚ) * 2 ^ K / (q.den : ℚ) := by
    rw [eq_div_iff hbQ, sub_mul, Rat.mul_den_eq_num]
    have : (x : ℚ) * q.den = q.num + ε * 2 ^ K := by exact_mod_cast hxbN
    rw [this]; ring
  refine ⟨K, x, ?_, ?_, ?_, ?_, ?_⟩
  · -- $K_0 \le K$
    have : K₀ ≤ R := by rw [hR]; omega
    omega
  · -- $X_0 \le x$
    have h1 : (X₀ : ℤ) * q.den < (x : ℤ) * q.den := by
      rw [hxbN]
      linarith only [habs, hK2Z, hR', hε2K, hK0]
    have h2 : (X₀ : ℤ) < x := lt_of_mul_lt_mul_right h1 (by positivity)
    exact_mod_cast h2.le
  · -- $x \ne q_j$
    intro hxq
    rw [hxq, sub_self] at hdiff
    have hεQ' : (ε : ℚ) ≠ 0 := by exact_mod_cast (by omega : ε ≠ 0)
    have : (ε : ℚ) * 2 ^ K / (q.den : ℚ) ≠ 0 :=
      div_ne_zero (mul_ne_zero hεQ' (by positivity)) hbQ
    exact this hdiff.symm
  · -- `Cong2 K x q_j`
    unfold Cong2
    have : ((x : ℚ) - q) / 2 ^ K = ((ε : ℤ) : ℚ) / (q.den : ℚ) := by
      rw [hdiff]; push_cast; field_simp
    rw [this]
    exact odd_den_div _ _ hbodd
  · -- $x\Pi^j \le C 2^K$
    have h1 : x * q.den ≤ (Q₀ + 1) * 2 ^ K := by
      have : (x : ℤ) * q.den ≤ ((Q₀ : ℤ) + 1) * 2 ^ K := by
        rw [hxbN]
        have hεQ'' : (ε : ℤ) * 2 ^ K ≤ (Q₀ : ℤ) * 2 ^ K :=
          mul_le_mul_of_nonneg_right (by rw [hεcast]; exact hεQ) (by positivity)
        have habs2 : q.num ≤ (q.num.natAbs : ℤ) := Int.le_natAbs
        linarith only [habs2, hK2Z, hR', hεQ'', hK0, hX0b]
      exact_mod_cast this
    calc x * Pm ^ j ≤ x * (Cκ * q.den) := Nat.mul_le_mul_left _ hb3
      _ = Cκ * (x * q.den) := by ring
      _ ≤ Cκ * ((Q₀ + 1) * 2 ^ K) := Nat.mul_le_mul_left _ h1
      _ = Cκ * (Q₀ + 1) * 2 ^ K := by ring

end Collatz.Buchi.R3.LevL
