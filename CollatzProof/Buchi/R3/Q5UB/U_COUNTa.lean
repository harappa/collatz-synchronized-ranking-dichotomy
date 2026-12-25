import CollatzProof.Buchi.R3.Q5UB.U_TERRAS

/-!
# Implementation of the module `U_COUNTa` of `R3/Q5UB`

An injection from falling seeds to walks. Proves its theorems with no gaps.

Outline of the proof:
* `isWalkF_orbW`: a reformulation of `orb_walk` (renumbering between `Fin` and `ℕ`).
* `rW_cast`: connects the product over `range` and the product over `Fin n` by `Fin.prod_univ_eq_prod_range`.
* `fcount_le_walks`: `FallSet` lies in $[0, 2^n)$, so it is finite and its `encard` is the `card` of its `toFinset`. The map
  $z \mapsto$ `orbW g n z` is injective on `FallSet`: two seeds with the same word satisfy $z \equiv z' \pmod{2^m2^n}$ by `orb_inj`,
  and both are $< 2^n \le 2^m2^n$, so they are equal. The image consists of walks satisfying `Q`. $1 \le z$ follows from `B < z`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal Topology

namespace UCOUNTa

/-- A number with exactly $n$ digits is less than $2^n$. -/
theorem lt_pow_of_bitLen (x n : ℕ) (h : R3.H2.bitLen x = n) : x < 2 ^ n := by
  rw [← h]
  exact Nat.lt_base_pow_length_digits (by norm_num)

/-- The set of falling seeds lies in $[0, 2^n)$. -/
theorem fallSet_sub {M : ℕ} (g : FMap M) (R : ℕ → ℕ → Prop) (B n : ℕ) :
    FallSet g R B n ⊆ ↑(Finset.range (2 ^ n)) := by
  intro x hx
  obtain ⟨-, hlen, -⟩ := hx
  simp only [Finset.coe_range, Set.mem_Iio]
  exact lt_pow_of_bitLen x n hlen

end UCOUNTa

theorem isWalkF_orbW (m : ℕ) (g : FMap (2 ^ m)) (hd : AllD2 g) (n z : ℕ) (hz : 1 ≤ z) :
    IsWalkF g n (orbW g n z) := by
  intro j
  exact orb_walk m g hd n z hz j j.isLt

theorem rW_cast {M : ℕ} (g : FMap M) (n z : ℕ) : ((rW g z n : ℚ) : ℝ) = rWr g n (orbW g n z) := by
  unfold rW rWr orbW
  rw [Rat.cast_prod, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp

open Classical in
/-- The number of falling seeds is at most the number of walks with the property `Q` of the sequences of the orbits of seeds (the injection of lemma 1, and the fact that the numbers with $n$ digits
are $2^{n-1} < M2^n$ consecutive integers). -/
theorem fcount_le_walks (m : ℕ) (g : FMap (2 ^ m)) (hd : AllD2 g) (R : ℕ → ℕ → Prop) (B n : ℕ)
    (Q : (Fin (n + 1) → Fin (2 ^ m)) → Prop) (hQ : ∀ z ∈ FallSet g R B n, Q (orbW g n z)) :
    ∃ N : ℕ, Fcount g R B n = N ∧
      N ≤ (Finset.univ.filter (fun w : Fin (n + 1) → Fin (2 ^ m) => IsWalkF g n w ∧ Q w)).card := by
  have hfin : (FallSet g R B n).Finite :=
    (Finset.finite_toSet _).subset (UCOUNTa.fallSet_sub g R B n)
  refine ⟨hfin.toFinset.card, ?_, ?_⟩
  · rw [fcount_eq, Set.Finite.encard_eq_coe_toFinset_card hfin]
  · apply Finset.card_le_card_of_injOn (fun z => orbW g n z)
    · intro z hz
      have hz' : z ∈ FallSet g R B n := hfin.mem_toFinset.mp hz
      have hz1 : 1 ≤ z := by have := hz'.1; omega
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isWalkF_orbW m g hd n z hz1, hQ z hz'⟩)
    · intro z hz z' hz' heq
      have hzF : z ∈ FallSet g R B n := hfin.mem_toFinset.mp hz
      have hzF' : z' ∈ FallSet g R B n := hfin.mem_toFinset.mp hz'
      have hz1 : 1 ≤ z := by have := hzF.1; omega
      have hz1' : 1 ≤ z' := by have := hzF'.1; omega
      have hcls : ∀ t ≤ n, g.cls (g.step^[t] z) = g.cls (g.step^[t] z') := by
        intro t ht
        have := congrFun heq ⟨t, by omega⟩
        simpa [orbW] using this
      have hmod := orb_inj m g hd n z z' hz1 hz1' hcls
      have hlt : z < 2 ^ n := UCOUNTa.lt_pow_of_bitLen z n hzF.2.1
      have hlt' : z' < 2 ^ n := UCOUNTa.lt_pow_of_bitLen z' n hzF'.2.1
      have hle : 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.le_mul_of_pos_left _ (by positivity)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      exact hmod

end Collatz.Buchi.R3.Q5UB
