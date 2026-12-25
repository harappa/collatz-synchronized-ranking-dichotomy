/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_NTB`.
Proves `exists_omega0` and `nt4`.

`nt4` is proved by induction on $\mathcal P$ (`Finset.induction_on`), via the strengthened form `UNTB.main`: simultaneously a period $T$ modulo $b$
(all of whose prime factors lie in $\mathcal P$) and the existence of a discrete logarithm of $u$. In the step adding a prime $p$, split $b = p^n b'$
($p \nmid b'$); use the induction hypothesis for $b'$ and `nt3` of the module `U_NTA` for $p^n$, and combine the exponents modulo $T'$ and modulo $p^{n-c}$ by the
Chinese remainder theorem (`Nat.chineseRemainder`).
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_NTA

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

/-- The simplification in the written proof: with $o := \varphi(D\prod_{p}p)$, $2^o \equiv 1 \pmod D$ and $v_p(2^o - 1) \ge 1$ ($p \in \mathcal P$).
$c_p$ may be taken to be $v_p(2^o - 1)$ itself; the written proof's way of fixing $c_p$ is not needed. -/
theorem exists_omega0 (D : ℕ) (hD : Odd D) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∃ o : ℕ, 1 ≤ o ∧ 2 ^ o ≡ 1 [MOD D] ∧ ∀ p ∈ P, 1 ≤ padicValNat p (2 ^ o - 1) := by
  set N := D * ∏ p ∈ P, p with hN
  have hcop : Nat.Coprime 2 N := by
    apply Nat.Coprime.mul_right (Nat.coprime_two_left.2 hD)
    apply Nat.coprime_prod_right_iff.2
    intro p hp
    exact (Nat.coprime_primes Nat.prime_two (hP p hp).1).2 (Ne.symm (hP p hp).2)
  have hD0 : 0 < D := hD.pos
  have hP0 : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).1.pos
  have hN0 : 0 < N := Nat.mul_pos hD0 hP0
  have hmod : 2 ^ N.totient ≡ 1 [MOD N] := Nat.ModEq.pow_totient hcop
  refine ⟨N.totient, Nat.totient_pos.2 hN0, hmod.of_mul_right _, fun p hp => ?_⟩
  have hpN : p ∣ N := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hp) D
  have hmodp : 2 ^ N.totient ≡ 1 [MOD p] := Nat.ModEq.of_dvd hpN hmod
  have h1 : 1 ≤ 2 ^ N.totient := Nat.one_le_two_pow
  have hdvd : p ∣ 2 ^ N.totient - 1 := (Nat.modEq_iff_dvd' h1).1 hmodp.symm
  have hlt : 2 ≤ 2 ^ N.totient := by
    have := Nat.totient_pos.2 hN0
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ N.totient := Nat.pow_le_pow_right (by norm_num) this
  have : Fact p.Prime := ⟨(hP p hp).1⟩
  exact one_le_padicValNat_of_dvd (by omega) hdvd

namespace UNTB

/-- Replacing the exponent using a period: if $\omega^T \equiv 1 \pmod m$ and $s \equiv s' \pmod T$, then $\omega^s \equiv \omega^{s'} \pmod m$. -/
theorem pow_congr_of_period {ω T m s s' : ℕ} (hT : ω ^ T ≡ 1 [MOD m]) (hs : s ≡ s' [MOD T]) :
    ω ^ s ≡ ω ^ s' [MOD m] := by
  have key : ∀ t, ω ^ t ≡ ω ^ (t % T) [MOD m] := by
    intro t
    have h1 : (ω ^ T) ^ (t / T) ≡ 1 [MOD m] := by simpa using hT.pow (t / T)
    calc ω ^ t = ω ^ (t % T) * (ω ^ T) ^ (t / T) := by
          rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ ω ^ (t % T) * 1 [MOD m] := Nat.ModEq.mul_left _ h1
      _ = ω ^ (t % T) := mul_one _
  have h := key s
  rw [show s % T = s' % T from hs] at h
  exact h.trans (key s').symm

/-- A multiple of a period is a period. -/
theorem pow_period_mul {ω T m : ℕ} (hT : ω ^ T ≡ 1 [MOD m]) (k : ℕ) : ω ^ (T * k) ≡ 1 [MOD m] := by
  rw [pow_mul]; simpa using hT.pow k

/-- The strengthened form of `nt4` (the form suited to induction on $\mathcal P$): there is a period modulo $b$ all of whose prime factors lie in $\mathcal P$,
and every $u \equiv 1 \pmod{\gcd(b, D\prod_{p}p^{c_p})}$ is congruent modulo $b$ to a power of $\omega_0$. -/
theorem main (D e ω₀ : ℕ) (hω2 : 2 ≤ ω₀) (hωD : ω₀ ≡ 1 [MOD D]) (P : Finset ℕ) :
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → (∀ p ∈ P, 1 ≤ padicValNat p (ω₀ - 1)) →
    ∀ b : ℕ, 0 < b → b ∣ D * ∏ p ∈ P, p ^ e →
      (∀ p ∈ P, p ∣ b → p ^ padicValNat p (ω₀ - 1) ∣ b) →
      (∃ T : ℕ, 0 < T ∧ (∀ q, q.Prime → q ∣ T → q ∈ P) ∧ ω₀ ^ T ≡ 1 [MOD b]) ∧
      ∀ u : ℕ, u ≡ 1 [MOD Nat.gcd b (D * ∏ p ∈ P, p ^ padicValNat p (ω₀ - 1))] →
        ∃ s, ω₀ ^ s ≡ u [MOD b] := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro _ _ b _ hb _
    simp only [Finset.prod_empty, mul_one] at hb ⊢
    refine ⟨⟨1, one_pos, fun q hq hqT => ?_, ?_⟩, fun u hu => ⟨0, ?_⟩⟩
    · exact absurd (Nat.le_of_dvd one_pos hqT) (by have := hq.one_lt; omega)
    · simpa using hωD.of_dvd hb
    · rw [Nat.gcd_eq_left hb] at hu
      simpa using hu.symm
  | insert p P hpP ih =>
    intro hP hc b hb0 hb hbc
    have hp : p.Prime := (hP p (Finset.mem_insert_self p P)).1
    have hp2 : p ≠ 2 := (hP p (Finset.mem_insert_self p P)).2
    have hc1 : 1 ≤ padicValNat p (ω₀ - 1) := hc p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime ∧ q ≠ 2 := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hc' : ∀ q ∈ P, 1 ≤ padicValNat q (ω₀ - 1) := fun q hq => hc q (Finset.mem_insert_of_mem hq)
    have hne : ∀ q ∈ P, q ≠ p := fun q hq h => hpP (h ▸ hq)
    rw [Finset.prod_insert hpP] at hb
    rw [Finset.prod_insert hpP]
    by_cases hpb : p ∣ b
    · -- $p \mid b$: $b = p^n b'$
      have hbb : p ^ b.factorization p * (b / p ^ b.factorization p) = b :=
        Nat.ordProj_mul_ordCompl_eq_self b p
      have hb'0 : 0 < b / p ^ b.factorization p := Nat.ordCompl_pos p hb0.ne'
      have hcop : p.Coprime (b / p ^ b.factorization p) := Nat.coprime_ordCompl hp hb0.ne'
      generalize b.factorization p = n at hbb hb'0 hcop
      generalize b / p ^ n = b' at hbb hb'0 hcop
      subst hbb
      have hcn : padicValNat p (ω₀ - 1) ≤ n := by
        have h1 := hbc p (Finset.mem_insert_self p P) hpb
        have h2 : (p ^ padicValNat p (ω₀ - 1)).Coprime b' := Nat.Coprime.pow_left _ hcop
        have h3 : p ^ padicValNat p (ω₀ - 1) ∣ p ^ n := h2.dvd_of_dvd_mul_right h1
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h3
      have hb'b : b' ∣ p ^ n * b' := dvd_mul_left _ _
      have hb'1 : b' ∣ D * ∏ q ∈ P, q ^ e := by
        have h1 : b' ∣ p ^ e * (D * ∏ q ∈ P, q ^ e) := by
          have := hb'b.trans hb
          rwa [mul_left_comm] at this
        exact (Nat.Coprime.pow_left e hcop).symm.dvd_of_dvd_mul_left h1
      have hbc' : ∀ q ∈ P, q ∣ b' → q ^ padicValNat q (ω₀ - 1) ∣ b' := by
        intro q hq hqb
        have h1 := hbc q (Finset.mem_insert_of_mem hq) (hqb.trans hb'b)
        have hqp : (q ^ padicValNat q (ω₀ - 1)).Coprime (p ^ n) :=
          Nat.Coprime.pow _ _ ((Nat.coprime_primes (hP' q hq).1 hp).2 (hne q hq))
        exact hqp.dvd_of_dvd_mul_left h1
      obtain ⟨⟨T', hT'0, hT'P, hT'⟩, hs'⟩ := ih hP' hc' b' hb'0 hb'1 hbc'
      obtain ⟨hper, hsurj⟩ := nt3 p hp hp2 (padicValNat p (ω₀ - 1)) n ω₀ hc1 hcn hω2 rfl
      have hpT' : ¬ p ∣ T' := fun h => hpP (hT'P p hp h)
      have hcoT : T'.Coprime (p ^ (n - padicValNat p (ω₀ - 1))) :=
        Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpT').symm
      have hcob : (p ^ n).Coprime b' := Nat.Coprime.pow_left n hcop
      refine ⟨⟨T' * p ^ (n - padicValNat p (ω₀ - 1)), Nat.mul_pos hT'0 (pow_pos hp.pos _), ?_, ?_⟩, ?_⟩
      · intro q hq hqT
        rcases (Nat.Prime.dvd_mul hq).1 hqT with h | h
        · exact Finset.mem_insert_of_mem (hT'P q hq h)
        · rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)]
          exact Finset.mem_insert_self p P
      · refine (Nat.modEq_and_modEq_iff_modEq_mul hcob).1 ⟨?_, ?_⟩
        · rw [mul_comm]; exact pow_period_mul hper T'
        · exact pow_period_mul hT' _
      · intro u hu
        have hu' : u ≡ 1 [MOD Nat.gcd b' (D * ∏ q ∈ P, q ^ padicValNat q (ω₀ - 1))] := by
          refine hu.of_dvd (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hb'b)
            ((Nat.gcd_dvd_right _ _).trans ?_))
          exact mul_dvd_mul_left D (dvd_mul_left _ _)
        have hup : u ≡ 1 [MOD p ^ padicValNat p (ω₀ - 1)] := by
          refine hu.of_dvd (Nat.dvd_gcd ?_ ?_)
          · exact (pow_dvd_pow p hcn).trans (dvd_mul_right _ _)
          · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) D
        obtain ⟨s', hs'u⟩ := hs' u hu'
        obtain ⟨sp, hspu⟩ := hsurj u hup
        obtain ⟨s, hs1, hs2⟩ := Nat.chineseRemainder hcoT s' sp
        refine ⟨s, (Nat.modEq_and_modEq_iff_modEq_mul hcob).1 ⟨?_, ?_⟩⟩
        · exact (pow_congr_of_period hper hs2).trans hspu
        · exact (pow_congr_of_period hT' hs1).trans hs'u
    · -- $p \nmid b$
      have hcop : b.Coprime (p ^ e) :=
        Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpb).symm
      have hb1 : b ∣ D * ∏ q ∈ P, q ^ e := by
        have h1 : b ∣ p ^ e * (D * ∏ q ∈ P, q ^ e) := by rwa [mul_left_comm] at hb
        exact hcop.dvd_of_dvd_mul_left h1
      have hbc' : ∀ q ∈ P, q ∣ b → q ^ padicValNat q (ω₀ - 1) ∣ b :=
        fun q hq => hbc q (Finset.mem_insert_of_mem hq)
      obtain ⟨⟨T, hT0, hTP, hT⟩, hs⟩ := ih hP' hc' b hb0 hb1 hbc'
      refine ⟨⟨T, hT0, fun q hq hqT => Finset.mem_insert_of_mem (hTP q hq hqT), hT⟩,
        fun u hu => hs u ?_⟩
      refine hu.of_dvd (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans ?_))
      exact mul_dvd_mul_left D (dvd_mul_left _ _)

end UNTB

/-- `nt4`: if $b \mid D\prod_{p \in \mathcal P}p^e$, $\omega_0 \equiv 1 \pmod D$, $c_p := v_p(\omega_0 - 1) \ge 1$ and
$p \mid b \Rightarrow p^{c_p} \mid b$, then every $u \equiv 1 \pmod{\gcd(b, D\prod p^{c_p})}$ is congruent modulo $b$ to some $\omega_0^s$. -/
theorem nt4 (D e : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ω₀ : ℕ) (hω2 : 2 ≤ ω₀)
    (hωD : ω₀ ≡ 1 [MOD D]) (hc : ∀ p ∈ P, 1 ≤ padicValNat p (ω₀ - 1)) (b : ℕ) (hb0 : 0 < b)
    (hb : b ∣ D * ∏ p ∈ P, p ^ e) (hbc : ∀ p ∈ P, p ∣ b → p ^ padicValNat p (ω₀ - 1) ∣ b) (u : ℕ)
    (hu : u ≡ 1 [MOD Nat.gcd b (D * ∏ p ∈ P, p ^ padicValNat p (ω₀ - 1))]) :
    ∃ s, ω₀ ^ s ≡ u [MOD b] :=
  (UNTB.main D e ω₀ hω2 hωD P hP hc b hb0 hb hbc).2 u hu

end Collatz.Buchi.R3.LevL
