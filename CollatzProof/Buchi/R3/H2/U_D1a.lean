import CollatzProof.Buchi.R3.H2.Defs

/-!
# Implementation of module `U_D1a`: bookkeeping and step 1 for Proposition `prop:pow2-mult`

`psi_orbit_pos` and `step1`. Internal lemmas are in `Collatz.Buchi.R3.H2.UD1a`. The $D_i$ over
$\mathbb Q$ of the paper are not used; instead the difference identity $2(\psi^iu'-\psi^iu)=2^{(\omega_i+1)^+}(u'-u)$ is shown by induction on `i`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H2

open Collatz.Buchi Collatz.SyncDicho Collatz.Buchi.R3.F34

namespace UD1a

/-- At points with positive values, the lift of `psiMap` to the integers is `psiZ`. -/
theorem psiMap_cast (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ) (hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ psiZ K e β n)
    (x : ℕ) (hx : 1 ≤ x) : ((psiMap K e β x : ℕ) : ℤ) = psiZ K e β x := by
  unfold psiMap
  exact Int.toNat_of_nonneg (by linarith [hpos x hx])

/-- The one-step exponent is at least $-1$. -/
theorem epsZ_ge (K : ℕ) (e : ℕ → ℕ) (x : ℕ) : -1 ≤ epsZ K e x := by
  unfold epsZ
  split_ifs
  · exact le_rfl
  · have : (0 : ℤ) ≤ (e (x % 2 ^ K) : ℤ) := Int.natCast_nonneg _
    linarith

/-- The one-step difference identity: for positive `x, x'` with the same residue, the one-step exponents are equal and
$2(\psi x' - \psi x) = 2^{(\epsilon(x)+1)^+}(x'-x)$. -/
theorem one_step (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ) (hK : 1 ≤ K)
    (hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ psiZ K e β n)
    (x x' : ℕ) (hx : 1 ≤ x) (hx' : 1 ≤ x') (hc : x % 2 ^ K = x' % 2 ^ K) :
    epsZ K e x' = epsZ K e x ∧
      2 * (((psiMap K e β x' : ℕ) : ℤ) - ((psiMap K e β x : ℕ) : ℤ)) =
        2 ^ (epsZ K e x + 1).toNat * ((x' : ℤ) - x) := by
  have hpar : x % 2 = x' % 2 := by
    have h2 : (2 : ℕ) ∣ 2 ^ K := dvd_pow_self 2 (by omega)
    rw [← Nat.mod_mod_of_dvd x h2, ← Nat.mod_mod_of_dvd x' h2, hc]
  rw [psiMap_cast K e β hpos x' hx', psiMap_cast K e β hpos x hx]
  unfold epsZ psiZ
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · have h0' : x' % 2 = 0 := by omega
    simp only [h0, h0', ite_true]
    refine ⟨trivial, ?_⟩
    have e1 : ((x / 2 : ℕ) : ℤ) * 2 = x := by
      have : x / 2 * 2 = x := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)
      exact_mod_cast this
    have e2 : ((x' / 2 : ℕ) : ℤ) * 2 = x' := by
      have : x' / 2 * 2 = x' := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0')
      exact_mod_cast this
    have ht : ((-1 : ℤ) + 1).toNat = 0 := by norm_num
    rw [ht, pow_zero, one_mul]
    linarith
  · have h1' : x' % 2 = 1 := by omega
    have hn0 : ¬ x % 2 = 0 := by omega
    have hn0' : ¬ x' % 2 = 0 := by omega
    simp only [hn0, hn0', ite_false, hc]
    refine ⟨trivial, ?_⟩
    have : ((e (x' % 2 ^ K) : ℤ) + 1).toNat = e (x' % 2 ^ K) + 1 := by
      exact_mod_cast Int.toNat_natCast (e (x' % 2 ^ K) + 1)
    rw [this, pow_succ]
    ring

/-- The recursion for the exponent. -/
theorem omg_succ (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ) (u i : ℕ) :
    omg K e β u (i + 1) = omg K e β u i + epsZ K e ((psiMap K e β)^[i] u) := by
  unfold omg
  rw [Finset.sum_range_succ]

theorem omg_zero (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ) (u : ℕ) : omg K e β u 0 = 0 := by
  unfold omg
  simp

end UD1a

open UD1a in
/-- By the positivity hypothesis, the orbits of positive integers stay in the positive integers, and `psiMap` agrees with `psiZ`. -/
theorem psi_orbit_pos (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ) (hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ psiZ K e β n) :
    ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ, 1 ≤ (psiMap K e β)^[i] n ∧
      (((psiMap K e β)^[i + 1] n : ℕ) : ℤ) = psiZ K e β ((psiMap K e β)^[i] n) := by
  intro n hn i
  have key : ∀ i : ℕ, 1 ≤ (psiMap K e β)^[i] n := by
    intro i
    induction i with
    | zero => simpa using hn
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := psiMap_cast K e β hpos _ ih
      have h1 := hpos _ ih
      omega
  refine ⟨key i, ?_⟩
  rw [Function.iterate_succ_apply']
  exact psiMap_cast K e β hpos _ (key i)

open UD1a in
/-- **Step 1**: for `u, u′` in the same class, if all exponents for `i < s` are nonnegative, then for `i ≤ s` the exponents are equal and the difference is
$2^{\omega_i}(u′-u)$ (written doubled, since at `i = s` the exponent can be $-1$). -/
theorem step1 (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ) (hK : 1 ≤ K) (hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ psiZ K e β n)
    (u u' s : ℕ) (hu : 1 ≤ u) (hu' : 1 ≤ u') (hc : u % 2 ^ K = u' % 2 ^ K)
    (hs : ∀ i, i < s → 0 ≤ omg K e β u i) :
    ∀ i, i ≤ s → omg K e β u' i = omg K e β u i ∧
      2 * ((((psiMap K e β)^[i] u' : ℕ) : ℤ) - (((psiMap K e β)^[i] u : ℕ) : ℤ)) =
        2 ^ (omg K e β u i + 1).toNat * ((u' : ℤ) - u) := by
  set f := psiMap K e β with hf
  have hD : ((2 ^ K : ℕ) : ℤ) ∣ (u' : ℤ) - u := (Nat.modEq_iff_dvd).1 hc
  intro i
  induction i with
  | zero =>
    intro _
    simp [omg_zero]
  | succ k ih =>
    intro hk
    obtain ⟨hom, hdiff⟩ := ih (by omega)
    have hωk : 0 ≤ omg K e β u k := hs k (by omega)
    set ω := omg K e β u k with hω
    -- The difference is 2^ω (u' - u)
    have hpow : (2 : ℤ) ^ (ω + 1).toNat = 2 * 2 ^ ω.toNat := by
      rw [show (ω + 1).toNat = ω.toNat + 1 by omega, pow_succ]; ring
    have hdk : (((f^[k] u' : ℕ) : ℤ) - ((f^[k] u : ℕ) : ℤ)) = 2 ^ ω.toNat * ((u' : ℤ) - u) := by
      rw [hpow] at hdiff; linarith
    -- Same residue
    have hck : f^[k] u % 2 ^ K = f^[k] u' % 2 ^ K := by
      apply Nat.modEq_iff_dvd.2
      rw [hdk]
      exact Dvd.dvd.mul_left hD _
    have hxk := (psi_orbit_pos K e β hpos u hu k).1
    have hxk' := (psi_orbit_pos K e β hpos u' hu' k).1
    obtain ⟨heps, hst⟩ := one_step K e β hK hpos _ _ hxk hxk' hck
    refine ⟨?_, ?_⟩
    · rw [omg_succ, omg_succ, hom, heps]
    · rw [omg_succ, ← hω]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [hst, hdk]
      set ε := epsZ K e (f^[k] u) with hε
      have hε1 : 0 ≤ ε + 1 := by linarith [epsZ_ge K e (f^[k] u)]
      have : (ω + ε + 1).toNat = (ε + 1).toNat + ω.toNat := by
        rw [show ω + ε + 1 = (ε + 1) + ω by ring]
        exact Int.toNat_add hε1 hωk
      rw [this, pow_add]
      ring

end Collatz.Buchi.R3.H2
