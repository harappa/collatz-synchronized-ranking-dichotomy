/-
Implementation of module `U_THM` of `R3/Z03`. It proves the lemmas without leaving placeholder markers.
Source: the proof of theorem `Z03.z03skPrime_stmt` in the written proof (by contradiction; the transposition `(p q)` gives a cycle of length `2j`).
-/
import CollatzProof.Buchi.R3.Z03.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z03

open Collatz.Buchi

/-! ## Theorem `Z03.z03skPrime_stmt` (the proof by contradiction of the written proof) -/

/-- `σ_π` at a prime: `σ_π(p) = π(p)`. -/
theorem sigmaPerm_prime (π : Equiv.Perm {p : ℕ // p.Prime}) (p : ℕ) (hp : p.Prime) :
    sigmaPerm π p = (π ⟨p, hp⟩ : ℕ) := by
  unfold sigmaPerm
  rw [ite_eq_right_of_eq_false _ _ (eq_false hp.ne_zero), hp.factorization,
    Finsupp.prod_single_index (by simp)]
  simp [primeExt, hp]

/-- The transposition fixes `S` (the elements of `S` differ from `p` and `q`). -/
theorem swap_fixes (S : Finset ℕ) (p q : {p : ℕ // p.Prime}) (hp : (p : ℕ) ∉ S) (hq : (q : ℕ) ∉ S) :
    ∀ r : {p : ℕ // p.Prime}, (r : ℕ) ∈ S → Equiv.swap p q r = r := by
  intro r hr
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    exact hp (h ▸ hr)
  · intro h
    exact hq (h ▸ hr)

namespace UTHM

/-- The elements of `S` are at most `S.sup id`. -/
theorem le_sup_id (S : Finset ℕ) (s : ℕ) (hs : s ∈ S) : s ≤ S.sup id :=
  Finset.le_sup (f := id) hs

/-- Numbers larger than `B := max (S.sup id) N₀` are not in `S`. -/
theorem not_mem_of_gt (S : Finset ℕ) (N₀ x : ℕ) (hx : max (S.sup id) N₀ < x) : x ∉ S := by
  intro hmem
  have h1 := le_sup_id S x hmem
  have h2 : S.sup id ≤ max (S.sup id) N₀ := le_max_left _ _
  omega

/-- The cycle sequence of the written proof (length `2j`): `T^i(p)` for `i ≤ j`, and `σ(T^{i-j}(p))` for `i > j`. -/
noncomputable def cycleSeq (σ : ℕ → ℕ) (p j : ℕ) (i : ℕ) : ℕ :=
  if i ≤ j then T^[i] p else σ (T^[i - j] p)

/-- Assembly of the cycle sequence: from each step of the first half `R (T^{i+1} p) (T^i p)` (`i < j`), each step of its image under `σ`, and the joint
`T^j p = σ p`, each step of `cycleSeq` is an edge of `R`. -/
theorem cycleSeq_step (R : ℕ → ℕ → Prop) (σ : ℕ → ℕ) (p j : ℕ)
    (hfst : ∀ i, i < j → R (T^[i + 1] p) (T^[i] p))
    (hsnd : ∀ i, i < j → R (σ (T^[i + 1] p)) (σ (T^[i] p)))
    (hjoin : T^[j] p = σ p) :
    ∀ i, i < 2 * j → R (cycleSeq σ p j (i + 1)) (cycleSeq σ p j i) := by
  intro i hi
  by_cases hij : i < j
  · have h1 : i + 1 ≤ j := hij
    have h2 : i ≤ j := le_of_lt hij
    simp only [cycleSeq, h1, h2, ↓reduceIte]
    exact hfst i hij
  · have hji : j ≤ i := Nat.le_of_not_lt hij
    have h1 : ¬ (i + 1 ≤ j) := by omega
    have hk : i - j < j := by omega
    have hsub : i + 1 - j = (i - j) + 1 := by omega
    -- `cycleSeq σ p j i = σ (T^[i - j] p)` (`i = j` is the joint)
    have hcur : cycleSeq σ p j i = σ (T^[i - j] p) := by
      by_cases h3 : i ≤ j
      · have hieq : i = j := le_antisymm h3 hji
        subst hieq
        simp only [cycleSeq, h3, ↓reduceIte, Nat.sub_self, Function.iterate_zero, id_eq]
        exact hjoin
      · simp only [cycleSeq, h3, ↓reduceIte]
    rw [hcur]
    simp only [cycleSeq, h1, ↓reduceIte, hsub]
    exact hsnd (i - j) hk

theorem cycleSeq_zero (σ : ℕ → ℕ) (p j : ℕ) : cycleSeq σ p j 0 = p := by
  simp [cycleSeq]

theorem cycleSeq_end (σ : ℕ → ℕ) (p j : ℕ) (hj : 1 ≤ j) :
    cycleSeq σ p j (2 * j) = σ (T^[j] p) := by
  have h1 : ¬ (2 * j ≤ j) := by omega
  have h2 : 2 * j - j = j := by omega
  simp only [cycleSeq, h1, ↓reduceIte, h2]

end UTHM

open UTHM in
theorem z03skPrime_of_z03p : z03p_stmt → z03skPrime_stmt := by
  intro hP S _hS R hinv hnc N₀
  by_contra hcon
  -- the hypothesis for contradiction: `T(n) ≺ n` for every odd `n` larger than `N₀`
  have hdesc : ∀ n, N₀ < n → n % 2 = 1 → R (T n) n := by
    intro n hn hodd
    by_contra hR
    exact hcon ⟨n, hn, hodd, hR⟩
  obtain ⟨p, q, j, hp, hq, hBp, hpq, hj, hqj, hmid⟩ := hP (max (S.sup id) N₀)
  have hpS : p ∉ S := not_mem_of_gt S N₀ p hBp
  have hqS : q ∉ S := not_mem_of_gt S N₀ q (lt_trans hBp hpq)
  have hN₀p : N₀ < p := lt_of_le_of_lt (le_max_right _ _) hBp
  -- the transposition `π = (p q)` and `σ = σ_π`
  set π : Equiv.Perm {p : ℕ // p.Prime} := Equiv.swap ⟨p, hp⟩ ⟨q, hq⟩ with hπ
  have hfix : ∀ r : {p : ℕ // p.Prime}, (r : ℕ) ∈ S → π r = r :=
    swap_fixes S ⟨p, hp⟩ ⟨q, hq⟩ hpS hqS
  have hσp : sigmaPerm π p = q := by
    rw [sigmaPerm_prime π p hp, hπ, Equiv.swap_apply_left]
  have hσq : sigmaPerm π q = p := by
    rw [sigmaPerm_prime π q hq, hπ, Equiv.swap_apply_right]
  -- each step of the first half: `T^i(p)` is odd and larger than `N₀`
  have hfst : ∀ i, i < j → R (T^[i + 1] p) (T^[i] p) := by
    intro i hi
    obtain ⟨hodd, hge⟩ := hmid i hi
    rw [Function.iterate_succ_apply']
    exact hdesc _ (lt_of_lt_of_le hN₀p hge) hodd
  -- each step of the second half: invariance
  have hsnd : ∀ i, i < j → R (sigmaPerm π (T^[i + 1] p)) (sigmaPerm π (T^[i] p)) := by
    intro i hi
    exact (hinv π hfix (T^[i] p) (T^[i + 1] p)).mp (hfst i hi)
  have hjoin : T^[j] p = sigmaPerm π p := by rw [hσp, hqj]
  have hstep := cycleSeq_step R (sigmaPerm π) p j hfst hsnd hjoin
  have hr : 1 ≤ 2 * j := by omega
  have hne := hnc (2 * j) hr (cycleSeq (sigmaPerm π) p j) hstep
  apply hne
  rw [cycleSeq_end _ p j hj, cycleSeq_zero, ← hqj, hσq]

end Collatz.Buchi.R3.Z03
