/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_NTA`.
Proves `nt3`. Written proof: the number-theoretic lemmas behind `nt3` (LTE is Mathlib's `padicValNat.pow_sub_pow`).

-/
import CollatzProof.Buchi.R3.LevL.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

/-- `nt3`: if $v_p(\omega - 1) = c \ge 1$, then the powers of $\omega$ exhaust $1 + p^c\mathbb Z$ modulo $p^n$, and
$\omega^{p^{n-c}} \equiv 1$. -/
theorem nt3 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (c n ω : ℕ) (hc : 1 ≤ c) (hcn : c ≤ n) (hω : 2 ≤ ω)
    (hv : padicValNat p (ω - 1) = c) :
    ω ^ (p ^ (n - c)) ≡ 1 [MOD p ^ n] ∧ ∀ u : ℕ, u ≡ 1 [MOD p ^ c] → ∃ s, ω ^ s ≡ u [MOD p ^ n] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : Odd p := hp.odd_of_ne_two hp2
  have hω1 : 1 < ω := by omega
  have hdvd1 : p ∣ ω - 1 := by
    have h := (padicValNat_dvd_iff_le (p := p) (n := 1) (by omega : ω - 1 ≠ 0)).2 (by omega)
    simpa using h
  have hnd : ¬ p ∣ ω := by
    intro h
    have h' : p ∣ (ω - 1) + 1 := by rwa [Nat.sub_add_cancel (by omega)]
    have h1 := (Nat.dvd_add_right hdvd1).1 h'
    have := Nat.le_of_dvd one_pos h1
    have := hp.one_lt
    omega
  have lte : ∀ k, k ≠ 0 → padicValNat p (ω ^ k - 1) = c + padicValNat p k := by
    intro k hk
    have := padicValNat.pow_sub_pow hp1 hω1 (by simpa using hdvd1) hnd hk
    simpa [hv] using this
  have hωc : ω ≡ 1 [MOD p ^ c] := by
    have : p ^ c ∣ ω - 1 := (padicValNat_dvd_iff_le (by omega)).2 (le_of_eq hv.symm)
    exact ((Nat.modEq_iff_dvd' (by omega)).2 this).symm
  have hpc1 : 1 < p ^ c := Nat.one_lt_pow (by omega) hp.one_lt
  constructor
  · have hk : p ^ (n - c) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have h1 := lte _ hk
    rw [padicValNat.prime_pow] at h1
    have hne : ω ^ p ^ (n - c) - 1 ≠ 0 := by
      have : 1 < ω ^ p ^ (n - c) := Nat.one_lt_pow hk hω1
      omega
    have : p ^ n ∣ ω ^ p ^ (n - c) - 1 := (padicValNat_dvd_iff_le hne).2 (by omega)
    exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).2 this).symm
  · intro u hu
    set K := p ^ (n - c) with hK
    have hpn : p ^ n = p ^ c * K := by rw [hK, ← pow_add]; congr 1; omega
    have hK0 : 0 < K := pow_pos hp.pos _
    have hpn0 : 0 < p ^ n := pow_pos hp.pos _
    have hpc0 : 0 < p ^ c := pow_pos hp.pos _
    have hres : ∀ s, ω ^ s % p ^ n % p ^ c = 1 := by
      intro s
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hcn)]
      have h := hωc.pow s
      rw [one_pow] at h
      unfold Nat.ModEq at h
      rw [h]; exact Nat.mod_eq_of_lt hpc1
    have key : ∀ s t, s < t → t < K → ¬ ω ^ s ≡ ω ^ t [MOD p ^ n] := by
      intro s t hst htK h
      have hd0 : t - s ≠ 0 := by omega
      have ht : ω ^ t = ω ^ s * ω ^ (t - s) := by rw [← pow_add]; congr 1; omega
      rw [ht] at h
      have hcop : Nat.gcd (p ^ n) (ω ^ s) = 1 := Nat.Coprime.pow n s ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)
      have h2 : ω ^ (t - s) ≡ 1 [MOD p ^ n] := by
        have : ω ^ s * ω ^ (t - s) ≡ ω ^ s * 1 [MOD p ^ n] := by rw [mul_one]; exact h.symm
        exact Nat.ModEq.cancel_left_of_coprime hcop this
      have hne : ω ^ (t - s) - 1 ≠ 0 := by have := Nat.one_lt_pow hd0 hω1; omega
      have h3 : p ^ n ∣ ω ^ (t - s) - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).1 h2.symm
      have h4 := (padicValNat_dvd_iff_le hne).1 h3
      rw [lte _ hd0] at h4
      have h5 : padicValNat p (t - s) < n - c := by
        by_contra hge
        push Not at hge
        have h6 : p ^ (n - c) ∣ t - s := (padicValNat_dvd_iff_le hd0).2 hge
        have := Nat.le_of_dvd (by omega) h6
        omega
      omega
    have hbound : ∀ x : ℕ, x % p ^ n / p ^ c < K := by
      intro x
      rw [Nat.div_lt_iff_lt_mul hpc0]
      calc x % p ^ n < p ^ n := Nat.mod_lt _ hpn0
        _ = K * p ^ c := by rw [hpn, mul_comm]
    have hrepr : ∀ x : ℕ, x % p ^ c = 1 → x = p ^ c * (x / p ^ c) + 1 := by
      intro x hx; have := Nat.div_add_mod x (p ^ c); omega
    let g : Fin K → Fin K := fun s => ⟨ω ^ s.1 % p ^ n / p ^ c, hbound _⟩
    have hginj : Function.Injective g := by
      intro s t hst
      simp only [g, Fin.mk.injEq] at hst
      have e1 := hrepr _ (hres s.1)
      have e2 := hrepr _ (hres t.1)
      have hm : ω ^ s.1 % p ^ n = ω ^ t.1 % p ^ n := by rw [e1, e2, hst]
      rcases lt_trichotomy s.1 t.1 with h | h | h
      · exact absurd hm (key s.1 t.1 h t.2)
      · exact Fin.ext h
      · exact absurd hm.symm (key t.1 s.1 h s.2)
    have hgsurj := Finite.injective_iff_surjective.1 hginj
    have hu' : u % p ^ n % p ^ c = 1 := by
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hcn)]
      unfold Nat.ModEq at hu
      rw [hu]; exact Nat.mod_eq_of_lt hpc1
    obtain ⟨s, hs⟩ := hgsurj ⟨u % p ^ n / p ^ c, hbound _⟩
    refine ⟨s.1, ?_⟩
    have hs' : ω ^ s.1 % p ^ n / p ^ c = u % p ^ n / p ^ c := by
      have := congrArg Fin.val hs
      simpa [g] using this
    unfold Nat.ModEq
    rw [hrepr _ (hres s.1), hrepr _ hu', hs']

end Collatz.Buchi.R3.LevL
