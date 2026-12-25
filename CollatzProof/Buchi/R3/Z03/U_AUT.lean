/-
Implementation of module `U_AUT` of `R3/Z03`.
Source: the automorphisms and the corollary in the written proof.
The core is `(σ_π n).factorization = mapDomain (primeExt π) n.factorization` (`n ≠ 0`, lemma `UAUT.factorization_sigmaPerm`).
-/
import CollatzProof.Buchi.R3.Z03.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z03

open Collatz.Buchi

namespace UAUT

/-- The value of `primeExt` at a prime `p`. -/
theorem primeExt_of_prime (π : Equiv.Perm {p : ℕ // p.Prime}) (p : ℕ) (hp : p.Prime) :
    primeExt π p = (π ⟨p, hp⟩ : ℕ) := by
  simp [primeExt, hp]

/-- `primeExt π` maps primes to primes. -/
theorem primeExt_prime (π : Equiv.Perm {p : ℕ // p.Prime}) (p : ℕ) (hp : p.Prime) :
    (primeExt π p).Prime := by
  rw [primeExt_of_prime π p hp]
  exact (π ⟨p, hp⟩).2

/-- `primeExt π.symm ∘ primeExt π = id` on primes. -/
theorem primeExt_symm_primeExt (π : Equiv.Perm {p : ℕ // p.Prime}) (p : ℕ) (hp : p.Prime) :
    primeExt π.symm (primeExt π p) = p := by
  rw [primeExt_of_prime π p hp, primeExt_of_prime π.symm _ (π ⟨p, hp⟩).2]
  simp

/-- The value of `σ_π` at `n ≠ 0` (the definition unfolded). -/
theorem sigmaPerm_of_ne_zero (π : Equiv.Perm {p : ℕ // p.Prime}) (n : ℕ) (hn : n ≠ 0) :
    sigmaPerm π n = n.factorization.prod (fun p e => primeExt π p ^ e) := by
  simp [sigmaPerm, hn]

/-- Write `σ_π n` as a product over `mapDomain`. -/
theorem sigmaPerm_eq_prod_mapDomain (π : Equiv.Perm {p : ℕ // p.Prime}) (n : ℕ) (hn : n ≠ 0) :
    sigmaPerm π n = (Finsupp.mapDomain (primeExt π) n.factorization).prod (fun p e => p ^ e) := by
  rw [sigmaPerm_of_ne_zero π n hn, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]

/-- The support of `mapDomain (primeExt π) n.factorization` consists of primes only. -/
theorem mapDomain_support_prime (π : Equiv.Perm {p : ℕ // p.Prime}) (n : ℕ) :
    ∀ p ∈ (Finsupp.mapDomain (primeExt π) n.factorization).support, p.Prime := by
  classical
  intro p hp
  have h := Finsupp.mapDomain_support hp
  rcases Finset.mem_image.mp h with ⟨q, hq, rfl⟩
  exact primeExt_prime π q (Nat.prime_of_mem_primeFactors (by simpa using hq))

/-- **Core**: `(σ_π n).factorization = mapDomain (primeExt π) n.factorization` (`n ≠ 0`). -/
theorem factorization_sigmaPerm (π : Equiv.Perm {p : ℕ // p.Prime}) (n : ℕ) (hn : n ≠ 0) :
    (sigmaPerm π n).factorization = Finsupp.mapDomain (primeExt π) n.factorization := by
  rw [sigmaPerm_eq_prod_mapDomain π n hn]
  exact Nat.prod_pow_factorization_eq_self (mapDomain_support_prime π n)

/-- If `n ≠ 0`, then `σ_π n ≠ 0`. -/
theorem sigmaPerm_ne_zero (π : Equiv.Perm {p : ℕ // p.Prime}) (n : ℕ) (hn : n ≠ 0) :
    sigmaPerm π n ≠ 0 := by
  rw [sigmaPerm_of_ne_zero π n hn]
  rw [Finsupp.prod, Finset.prod_ne_zero_iff]
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  exact pow_ne_zero _ (primeExt_prime π p hpp).ne_zero

end UAUT

open UAUT

/-! ## The corollary (automorphisms of the multiplicative structure) -/

theorem sigmaPerm_zero (π : Equiv.Perm {p : ℕ // p.Prime}) : sigmaPerm π 0 = 0 := by
  simp [sigmaPerm]

theorem sigmaPerm_mul (π : Equiv.Perm {p : ℕ // p.Prime}) (a b : ℕ) :
    sigmaPerm π (a * b) = sigmaPerm π a * sigmaPerm π b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [sigmaPerm_zero]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [sigmaPerm_zero]
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  rw [sigmaPerm_of_ne_zero π _ (mul_ne_zero ha' hb'), sigmaPerm_of_ne_zero π a ha',
    sigmaPerm_of_ne_zero π b hb', Nat.factorization_mul ha' hb',
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

theorem sigmaPerm_symm (π : Equiv.Perm {p : ℕ // p.Prime}) (n : ℕ) :
    sigmaPerm π.symm (sigmaPerm π n) = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sigmaPerm_zero]
  rw [sigmaPerm_of_ne_zero π.symm _ (sigmaPerm_ne_zero π n hn), factorization_sigmaPerm π n hn,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  apply Finsupp.prod_congr
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  rw [primeExt_symm_primeExt π p hpp]

/-- If `π` fixes all prime factors of `n ≠ 0`, then `σ_π(n) = n` (`n = 0` is also fixed). -/
theorem sigmaPerm_fix (π : Equiv.Perm {p : ℕ // p.Prime}) (n : ℕ)
    (h : ∀ p : {p : ℕ // p.Prime}, (p : ℕ) ∈ n.primeFactors → π p = p) : sigmaPerm π n = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact sigmaPerm_zero π
  rw [sigmaPerm_of_ne_zero π n hn]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  apply Finsupp.prod_congr
  intro p hp
  have hmem : p ∈ n.primeFactors := by simpa using hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hmem
  rw [primeExt_of_prime π p hpp, h ⟨p, hpp⟩ hmem]

/-- `σ_π` is an automorphism of `(ℕ, ×)`. -/
noncomputable def sigmaEquiv (π : Equiv.Perm {p : ℕ // p.Prime}) : Lmul.Equiv ℕ ℕ where
  toFun := sigmaPerm π
  invFun := sigmaPerm π.symm
  left_inv := sigmaPerm_symm π
  right_inv := by
    intro n
    have h := sigmaPerm_symm π.symm n
    rwa [Equiv.symm_symm] at h
  map_fun' := by
    intro n f x
    cases f
    exact sigmaPerm_mul π (x 0) (x 1)
  map_rel' := by intro n r; exact Empty.elim r

theorem sigmaEquiv_apply (π : Equiv.Perm {p : ℕ // p.Prime}) (n : ℕ) :
    sigmaEquiv π n = sigmaPerm π n := rfl

/-- A definable relation is invariant under permutations fixing the prime factors of the parameters. -/
theorem permInvariant_of_definable (R : ℕ → ℕ → Prop) (h : MulDefinableParam R) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ PermInvariant S R := by
  classical
  obtain ⟨r, φ, c, hR⟩ := h
  refine ⟨Finset.univ.biUnion (fun i => (c i).primeFactors), ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, -, hi⟩
    exact Nat.prime_of_mem_primeFactors hi
  · intro π hπ x y
    have hfix : ∀ i, sigmaPerm π (c i) = c i := by
      intro i
      apply sigmaPerm_fix
      intro p hp
      exact hπ p (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩)
    have hcomp : (sigmaEquiv π ∘ Sum.elim ![y, x] c) =
        Sum.elim ![sigmaPerm π y, sigmaPerm π x] c := by
      funext v
      rcases v with j | i
      · fin_cases j <;> simp [sigmaEquiv_apply]
      · simp [sigmaEquiv_apply, hfix]
    rw [hR x y, hR (sigmaPerm π x) (sigmaPerm π y), ← hcomp]
    exact (FirstOrder.Language.StrongHomClass.realize_formula (sigmaEquiv π) φ).symm

theorem z03skCor_of_z03skPrime : z03skPrime_stmt → z03skCor_stmt := by
  intro hSK R hdef hnc hall
  obtain ⟨S, hS, hinv⟩ := permInvariant_of_definable R hdef
  obtain ⟨n, hn, -, hnot⟩ := hSK S hS R hinv hnc 2
  exact hnot (hall n hn)

end Collatz.Buchi.R3.Z03
